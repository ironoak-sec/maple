use std::collections::{HashMap, HashSet};

use maple_ir::{
    BasicBlock, BlockId, Callee, FnId, GlobalId, LocalId, MirFn, MirGlobal, MirInst, MirInstKind,
    MirLocal, MirModule, MirTerm, MirType, Operand, Place, Rvalue,
};

use crate::{
    RULE_MISSING_AUTH, RULE_RESOURCE_LEAK, RULE_SHARED_STATE_RACE, RULE_WRONG_RETURN_CHECK,
    guard_dominance::mine_guard_dominance, mine_workspace_invariants,
    pair_lifecycle::mine_pair_lifecycle, return_contracts::mine_return_contracts,
};

const I32: MirType = MirType::Int {
    bits: 32,
    signed: true,
};
const PTR: MirType = MirType::Ptr { elem_bits: None };

fn empty_module(file_id: u32, path: &str) -> MirModule {
    MirModule {
        file_id,
        path: path.to_string(),
        language: "c",
        imports: Vec::new(),
        globals: Vec::new(),
        unions: HashSet::new(),
        classes: Vec::new(),
        functions: Vec::new(),
        defines: HashMap::new(),
    }
}

fn loc(id: u32, name: &str, ty: MirType, type_name: Option<&str>) -> MirLocal {
    MirLocal {
        id: LocalId(id),
        name: name.to_string(),
        ty,
        type_name: type_name.map(str::to_string),
        is_param: false,
        is_ref_param: false,
        is_const: false,
        is_union: false,
        stack_array_len: None,
        span: (0, 0),
    }
}

fn global(id: u32, name: &str) -> MirGlobal {
    MirGlobal {
        id: GlobalId(id),
        name: name.to_string(),
        ty: I32,
        init_const: None,
        is_const: false,
        is_static: false,
        is_static_array: false,
        is_union: false,
        span: (0, 0),
    }
}

fn make_fn(
    id: u32,
    file_id: u32,
    name: &str,
    locals: Vec<MirLocal>,
    blocks: Vec<BasicBlock>,
) -> MirFn {
    MirFn {
        id: FnId(id),
        file_id,
        name: name.to_string(),
        class_name: None,
        qualified_name: name.to_string(),
        params: Vec::new(),
        return_ty: I32,
        annotations: Vec::new(),
        is_method: false,
        is_constructor: false,
        is_async: false,
        is_test: false,
        locals,
        blocks,
        span: (0, 100),
    }
}

fn call(dest: Option<LocalId>, name: &str, args: Vec<Operand>, span: (u32, u32)) -> MirInst {
    MirInst {
        kind: MirInstKind::Call {
            dest,
            callee: Callee::Direct(name.to_string()),
            arg_names: vec![None; args.len()],
            args,
            is_new: false,
        },
        span,
    }
}

fn store(place: Place, value: Operand, span: (u32, u32)) -> MirInst {
    MirInst {
        kind: MirInstKind::Store { place, value },
        span,
    }
}

fn field_place(base_id: u32, field: &str) -> Place {
    Place::Field {
        base: Box::new(Place::Local(LocalId(base_id))),
        field: field.to_string(),
    }
}

fn bb(id: u32, insts: Vec<MirInst>, term: MirTerm) -> BasicBlock {
    BasicBlock {
        id: BlockId(id),
        insts,
        term,
    }
}

fn int_op(v: i128) -> Operand {
    Operand::ConstInt(v, I32)
}

fn loc_op(id: u32) -> Operand {
    Operand::Copy(Place::Local(LocalId(id)))
}

fn checked_call_fn(id: u32, file_id: u32, callee: &str) -> MirFn {
    make_fn(
        id,
        file_id,
        &format!("caller_{id}"),
        vec![loc(0, "rc", I32, None)],
        vec![
            bb(
                0,
                vec![call(
                    Some(LocalId(0)),
                    callee,
                    vec![],
                    (id * 10, id * 10 + 5),
                )],
                MirTerm::Branch {
                    cond: loc_op(0),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                    span: (0, 0),
                },
            ),
            bb(1, vec![], MirTerm::Return(Some(int_op(1)), (0, 0))),
            bb(2, vec![], MirTerm::Return(Some(int_op(0)), (0, 0))),
        ],
    )
}

fn checked_via_return_fn(id: u32, file_id: u32, callee: &str) -> MirFn {
    make_fn(
        id,
        file_id,
        &format!("ret_caller_{id}"),
        vec![loc(0, "rc", I32, None)],
        vec![bb(
            0,
            vec![call(
                Some(LocalId(0)),
                callee,
                vec![],
                (id * 10, id * 10 + 5),
            )],
            MirTerm::Return(Some(loc_op(0)), (id * 10 + 6, id * 10 + 9)),
        )],
    )
}

fn unchecked_used_fn(id: u32, file_id: u32, callee: &str, span: (u32, u32)) -> MirFn {
    make_fn(
        id,
        file_id,
        &format!("unchecked_used_{id}"),
        vec![loc(0, "rc", PTR, None)],
        vec![bb(
            0,
            vec![
                call(Some(LocalId(0)), callee, vec![], span),
                call(None, "consume", vec![loc_op(0)], (span.1 + 1, span.1 + 5)),
            ],
            MirTerm::Return(None, (0, 0)),
        )],
    )
}

fn unchecked_ignored_fn(id: u32, file_id: u32, callee: &str, span: (u32, u32)) -> MirFn {
    make_fn(
        id,
        file_id,
        &format!("unchecked_ign_{id}"),
        vec![],
        vec![bb(
            0,
            vec![call(None, callee, vec![], span)],
            MirTerm::Return(None, (0, 0)),
        )],
    )
}

fn guarded_global_fn(
    id: u32,
    file_id: u32,
    guard: Option<&str>,
    gid: u32,
    span: (u32, u32),
) -> MirFn {
    let mut insts = Vec::new();
    if let Some(g) = guard {
        insts.push(call(None, g, vec![], (id * 20, id * 20 + 5)));
    }
    insts.push(store(Place::Global(GlobalId(gid)), int_op(1), span));
    make_fn(
        id,
        file_id,
        &format!("mut_{id}"),
        vec![],
        vec![bb(0, insts, MirTerm::Return(None, (0, 0)))],
    )
}

fn field_write_fn(
    id: u32,
    file_id: u32,
    name: &str,
    guard: Option<&str>,
    span: (u32, u32),
) -> MirFn {
    let mut insts = Vec::new();
    if let Some(g) = guard {
        insts.push(call(None, g, vec![], (id * 20, id * 20 + 5)));
    }
    insts.push(store(field_place(0, "balance"), int_op(1), span));
    make_fn(
        id,
        file_id,
        name,
        vec![loc(0, "acc", PTR, Some("Account"))],
        vec![bb(0, insts, MirTerm::Return(None, (0, 0)))],
    )
}

fn paired_lifecycle_fn(id: u32, file_id: u32, acq: &str, use_fn: &str, rel: &str) -> MirFn {
    make_fn(
        id,
        file_id,
        &format!("use_res_{id}"),
        vec![loc(0, "h", PTR, None)],
        vec![
            bb(
                0,
                vec![call(Some(LocalId(0)), acq, vec![], (id * 30, id * 30 + 6))],
                MirTerm::Branch {
                    cond: loc_op(0),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                    span: (0, 0),
                },
            ),
            bb(
                1,
                vec![
                    call(None, use_fn, vec![loc_op(0)], (id * 30 + 7, id * 30 + 12)),
                    call(None, rel, vec![loc_op(0)], (id * 30 + 13, id * 30 + 20)),
                ],
                MirTerm::Return(None, (0, 0)),
            ),
            bb(2, vec![], MirTerm::Return(None, (0, 0))),
        ],
    )
}

#[test]
fn return_contract_flags_1_of_15_unchecked_used() {
    let mut m = empty_module(0, "svc.c");
    for i in 0..13 {
        m.functions.push(checked_call_fn(i, 0, "parse_token"));
    }
    m.functions
        .push(checked_via_return_fn(13, 0, "parse_token"));
    m.functions
        .push(unchecked_used_fn(14, 0, "parse_token", (500, 514)));

    let findings = mine_return_contracts(&[m]);
    assert_eq!(findings.len(), 1, "got {findings:?}");
    let f = &findings[0];
    assert_eq!(
        (f.rule_id, f.file_id, f.span, f.support, f.violations),
        (RULE_WRONG_RETURN_CHECK, 0, (500, 514), 14, 1)
    );
    assert!((f.confidence - (14.0 / 15.0)).abs() < 1e-6);
    assert!(
        f.message.contains("parse_token")
            && f.message.contains("14/15")
            && f.message.contains("93%")
    );
}

#[test]
fn return_contract_flags_discarded_return_on_high_ratio_callee() {
    let mut m = empty_module(1, "auth.c");
    for i in 0..6 {
        m.functions.push(checked_call_fn(i, 1, "verify_mac"));
    }
    m.functions
        .push(unchecked_ignored_fn(6, 1, "verify_mac", (220, 232)));

    let findings = mine_return_contracts(&[m]);
    assert_eq!(findings.len(), 1);
    assert_eq!(
        (findings[0].rule_id, findings[0].span),
        (RULE_WRONG_RETURN_CHECK, (220, 232))
    );
    assert!(findings[0].message.contains("6/7") && findings[0].message.contains("86%"));
}

#[test]
fn return_contract_ignores_printf_like_and_low_ratio_and_small_counts() {
    let mut m = empty_module(0, "noise.c");
    for i in 0..10 {
        m.functions
            .push(unchecked_ignored_fn(i, 0, "printf", (i * 10, i * 10 + 6)));
    }
    for i in 10..17 {
        m.functions.push(checked_call_fn(i, 0, "maybe_check"));
    }
    for i in 17..20 {
        m.functions
            .push(unchecked_used_fn(i, 0, "maybe_check", (i * 10, i * 10 + 6)));
    }
    for i in 20..23 {
        m.functions.push(checked_call_fn(i, 0, "rare_fn"));
    }
    m.functions
        .push(unchecked_used_fn(23, 0, "rare_fn", (300, 310)));
    for i in 24..41 {
        m.functions.push(checked_call_fn(i, 0, "three_misses"));
    }
    for i in 41..44 {
        m.functions.push(unchecked_used_fn(
            i,
            0,
            "three_misses",
            (i * 10, i * 10 + 6),
        ));
    }
    assert!(mine_return_contracts(&[m]).is_empty());
}

#[test]
fn return_contract_treats_alias_checked_via_branch_as_checked() {
    let mut m = empty_module(0, "alias.c");
    for i in 0..6 {
        m.functions.push(make_fn(
            i,
            0,
            &format!("f_{i}"),
            vec![loc(0, "raw", PTR, None), loc(1, "alias", PTR, None)],
            vec![
                bb(
                    0,
                    vec![
                        call(Some(LocalId(0)), "fetch_cfg", vec![], (i * 10, i * 10 + 4)),
                        MirInst {
                            kind: MirInstKind::Assign {
                                dest: LocalId(1),
                                rvalue: Rvalue::Use(loc_op(0)),
                            },
                            span: (0, 0),
                        },
                    ],
                    MirTerm::Branch {
                        cond: loc_op(1),
                        then_bb: BlockId(1),
                        else_bb: BlockId(2),
                        span: (0, 0),
                    },
                ),
                bb(1, vec![], MirTerm::Return(None, (0, 0))),
                bb(2, vec![], MirTerm::Return(None, (0, 0))),
            ],
        ));
    }
    m.functions
        .push(unchecked_used_fn(6, 0, "fetch_cfg", (900, 910)));

    let findings = mine_return_contracts(&[m]);
    assert_eq!(findings.len(), 1);
    assert!(findings[0].message.contains("6/7"));
}

#[test]
fn guard_dominance_flags_1_of_10_unguarded_global_write() {
    let mut m = empty_module(0, "bank.c");
    m.globals.push(global(0, "g_balance"));
    for i in 0..9 {
        m.functions.push(guarded_global_fn(
            i,
            0,
            Some("verify_session"),
            0,
            (i * 20 + 6, i * 20 + 12),
        ));
    }
    m.functions
        .push(guarded_global_fn(9, 0, None, 0, (400, 415)));

    let findings = mine_guard_dominance(&[m]);
    assert_eq!(findings.len(), 1, "got {findings:?}");
    let f = &findings[0];
    assert_eq!(
        (f.rule_id, f.span, f.support, f.violations),
        (RULE_MISSING_AUTH, (400, 415), 9, 1)
    );
    assert!(
        f.message.contains("g_balance")
            && f.message.contains("verify_session")
            && f.message.contains("9/10")
            && f.message.contains("90%")
    );
}

#[test]
fn guard_dominance_flags_struct_field_missing_lock_and_exempts_ctor_init_test() {
    let mut m = empty_module(2, "acct.c");
    for i in 0..9 {
        m.functions.push(field_write_fn(
            i,
            2,
            &format!("update_{i}"),
            Some("acquire_lock"),
            (i * 20 + 6, i * 20 + 12),
        ));
    }
    let mut ctor = field_write_fn(9, 2, "Account_ctor", None, (300, 310));
    ctor.is_constructor = true;
    m.functions.push(ctor);
    m.functions
        .push(field_write_fn(10, 2, "init_account", None, (320, 330)));
    let mut test_fn = field_write_fn(11, 2, "check_balance", None, (340, 350));
    test_fn.is_test = true;
    m.functions.push(test_fn);
    // Conditional branch guard does NOT dominate the write.
    m.functions.push(make_fn(
        12,
        2,
        "conditional_lock_update",
        vec![
            loc(0, "acc", PTR, Some("Account")),
            loc(1, "cond", MirType::Bool, None),
        ],
        vec![
            bb(
                0,
                vec![],
                MirTerm::Branch {
                    cond: loc_op(1),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                    span: (0, 0),
                },
            ),
            bb(
                1,
                vec![call(None, "acquire_lock", vec![], (500, 505))],
                MirTerm::Goto(BlockId(2)),
            ),
            bb(
                2,
                vec![store(field_place(0, "balance"), int_op(5), (520, 535))],
                MirTerm::Return(None, (0, 0)),
            ),
        ],
    ));

    let findings = mine_guard_dominance(&[m]);
    assert_eq!(findings.len(), 1, "got {findings:?}");
    assert_eq!(
        (findings[0].rule_id, findings[0].span),
        (RULE_SHARED_STATE_RACE, (520, 535))
    );
    assert!(
        findings[0].message.contains("Account.balance")
            && findings[0].message.contains("acquire_lock")
            && findings[0].message.contains("9/10")
    );
}

#[test]
fn guard_dominance_respects_min_fns_and_max_violations() {
    let mut m = empty_module(0, "small.c");
    m.globals.push(global(0, "g_small"));
    m.globals.push(global(1, "g_noisy"));
    for i in 0..3 {
        m.functions
            .push(guarded_global_fn(i, 0, Some("g_guard"), 0, (2, 3)));
    }
    m.functions.push(guarded_global_fn(3, 0, None, 0, (4, 5)));
    for i in 0..17 {
        m.functions
            .push(guarded_global_fn(10 + i, 0, Some("n_guard"), 1, (2, 3)));
    }
    for i in 0..3 {
        m.functions
            .push(guarded_global_fn(30 + i, 0, None, 1, (4, 5)));
    }
    assert!(mine_guard_dominance(&[m]).is_empty());
}

#[test]
fn pair_lifecycle_learns_pair_flags_early_return_and_exempts_escapes() {
    let mut m = empty_module(3, "chan.c");
    m.globals.push(global(0, "g_chan"));
    for i in 0..4 {
        m.functions.push(paired_lifecycle_fn(
            i,
            3,
            "open_chan",
            "send_chan",
            "close_chan",
        ));
    }
    // Returned-handle factory (with null check) -> exempt.
    m.functions.push(make_fn(
        4,
        3,
        "make_chan",
        vec![loc(0, "h", PTR, None)],
        vec![
            bb(
                0,
                vec![call(Some(LocalId(0)), "open_chan", vec![], (200, 210))],
                MirTerm::Branch {
                    cond: loc_op(0),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                    span: (0, 0),
                },
            ),
            bb(1, vec![], MirTerm::Return(Some(loc_op(0)), (215, 225))),
            bb(
                2,
                vec![],
                MirTerm::Return(Some(Operand::ConstNull), (226, 236)),
            ),
        ],
    ));
    // Stored in global or struct field -> exempt.
    m.functions.push(make_fn(
        5,
        3,
        "stash_global",
        vec![loc(0, "h", PTR, None)],
        vec![bb(
            0,
            vec![
                call(Some(LocalId(0)), "open_chan", vec![], (250, 260)),
                store(Place::Global(GlobalId(0)), loc_op(0), (261, 270)),
            ],
            MirTerm::Return(None, (271, 275)),
        )],
    ));
    m.functions.push(make_fn(
        6,
        3,
        "stash_field",
        vec![loc(0, "ctx", PTR, Some("Ctx")), loc(1, "h", PTR, None)],
        vec![bb(
            0,
            vec![
                call(Some(LocalId(1)), "open_chan", vec![], (280, 290)),
                store(field_place(0, "ch"), loc_op(1), (291, 300)),
            ],
            MirTerm::Return(None, (301, 305)),
        )],
    ));
    // Early-return error path after non-null acquire without `close_chan` -> flagged!
    m.functions.push(make_fn(
        7,
        3,
        "leaky_handler",
        vec![loc(0, "h", PTR, None), loc(1, "err", MirType::Bool, None)],
        vec![
            bb(
                0,
                vec![call(Some(LocalId(0)), "open_chan", vec![], (400, 410))],
                MirTerm::Branch {
                    cond: loc_op(0),
                    then_bb: BlockId(1),
                    else_bb: BlockId(4),
                    span: (0, 0),
                },
            ),
            bb(
                1,
                vec![],
                MirTerm::Branch {
                    cond: loc_op(1),
                    then_bb: BlockId(2),
                    else_bb: BlockId(3),
                    span: (0, 0),
                },
            ),
            bb(2, vec![], MirTerm::Return(Some(int_op(-1)), (450, 460))),
            bb(
                3,
                vec![call(None, "close_chan", vec![loc_op(0)], (465, 475))],
                MirTerm::Return(Some(int_op(0)), (476, 484)),
            ),
            bb(4, vec![], MirTerm::Return(Some(int_op(-1)), (415, 425))),
        ],
    ));

    let findings = mine_pair_lifecycle(&[m]);
    assert_eq!(findings.len(), 1, "got {findings:?}");
    let f = &findings[0];
    assert_eq!(
        (f.rule_id, f.file_id, f.span, f.support),
        (RULE_RESOURCE_LEAK, 3, (450, 460), 5)
    );
    assert!(
        f.message.contains("open_chan")
            && f.message.contains("close_chan")
            && f.message.contains("5/5")
            && !f.message.contains("send_chan")
    );
}

#[test]
fn pair_lifecycle_ignores_pairs_below_min_functions() {
    let mut m = empty_module(0, "tiny.c");
    for i in 0..3 {
        m.functions.push(paired_lifecycle_fn(
            i,
            0,
            "rare_open",
            "rare_use",
            "rare_close",
        ));
    }
    m.functions.push(make_fn(
        3,
        0,
        "leak_one",
        vec![loc(0, "h", PTR, None)],
        vec![bb(
            0,
            vec![call(Some(LocalId(0)), "rare_open", vec![], (100, 110))],
            MirTerm::Return(None, (111, 120)),
        )],
    ));
    assert!(mine_pair_lifecycle(&[m]).is_empty());
}

#[test]
fn mine_workspace_invariants_combines_and_sorts_all_three_miners() {
    let mut m1 = empty_module(1, "a.c");
    m1.globals.push(global(0, "g_cfg"));
    for i in 0..6 {
        m1.functions.push(checked_call_fn(i, 1, "check_hdr"));
        m1.functions
            .push(guarded_global_fn(10 + i, 1, Some("auth_ok"), 0, (2, 3)));
    }
    m1.functions
        .push(unchecked_used_fn(20, 1, "check_hdr", (50, 58)));

    let mut m2 = empty_module(0, "b.c");
    m2.globals.push(global(0, "g_cfg"));
    m2.functions
        .push(guarded_global_fn(0, 0, None, 0, (10, 18)));
    for i in 1..5 {
        m2.functions
            .push(paired_lifecycle_fn(i, 0, "tx_begin", "tx_apply", "tx_end"));
    }
    m2.functions.push(make_fn(
        5,
        0,
        "tx_leak",
        vec![loc(0, "tx", PTR, None)],
        vec![bb(
            0,
            vec![call(Some(LocalId(0)), "tx_begin", vec![], (80, 90))],
            MirTerm::Return(None, (95, 102)),
        )],
    ));

    let findings = mine_workspace_invariants(&[m1, m2]);
    assert_eq!(findings.len(), 3, "got {findings:?}");
    assert_eq!(
        (findings[0].file_id, findings[0].rule_id),
        (0, RULE_MISSING_AUTH)
    );
    assert_eq!(
        (findings[1].file_id, findings[1].rule_id),
        (0, RULE_RESOURCE_LEAK)
    );
    assert_eq!(
        (findings[2].file_id, findings[2].rule_id),
        (1, RULE_WRONG_RETURN_CHECK)
    );
}

#[test]
fn return_contract_tracks_global_store_before_branch_check() {
    let mut m = empty_module(0, "io.c");
    m.globals.push(global(0, "g_fd"));
    for i in 0..6 {
        m.functions.push(make_fn(
            i,
            0,
            &format!("open_checked_{i}"),
            vec![loc(0, "tmp", I32, None), loc(1, "bad", I32, None)],
            vec![
                bb(
                    0,
                    vec![
                        call(Some(LocalId(0)), "open_res", vec![], (i * 10, i * 10 + 4)),
                        store(Place::Global(GlobalId(0)), loc_op(0), (i * 10, i * 10 + 5)),
                        MirInst {
                            kind: MirInstKind::Assign {
                                dest: LocalId(1),
                                rvalue: Rvalue::Use(Operand::Copy(Place::Global(GlobalId(0)))),
                            },
                            span: (i * 10 + 6, i * 10 + 9),
                        },
                    ],
                    MirTerm::Branch {
                        cond: loc_op(1),
                        then_bb: BlockId(1),
                        else_bb: BlockId(2),
                        span: (0, 0),
                    },
                ),
                bb(1, vec![], MirTerm::Return(Some(int_op(-1)), (0, 0))),
                bb(2, vec![], MirTerm::Return(Some(int_op(0)), (0, 0))),
            ],
        ));
    }
    m.functions
        .push(unchecked_ignored_fn(6, 0, "open_res", (900, 910)));

    let findings = mine_return_contracts(&[m]);
    assert_eq!(findings.len(), 1, "got {findings:?}");
    assert_eq!(findings[0].span, (900, 910));
    assert!(findings[0].message.contains("6/7"));
}

#[test]
fn guard_dominance_excludes_value_producers_and_factories() {
    let mut m = empty_module(0, "factory.c");
    for i in 0..8 {
        m.functions.push(make_fn(
            i,
            0,
            &format!("make_item_{i}"),
            vec![loc(0, "h", PTR, Some("Item"))],
            vec![bb(
                0,
                vec![
                    call(
                        Some(LocalId(0)),
                        "create_item",
                        vec![],
                        (i * 10, i * 10 + 4),
                    ),
                    store(field_place(0, "kind"), int_op(1), (i * 10 + 5, i * 10 + 9)),
                ],
                MirTerm::Return(Some(loc_op(0)), (0, 0)),
            )],
        ));
    }
    m.functions.push(make_fn(
        8,
        0,
        "dup_item",
        vec![loc(0, "h", PTR, Some("Item"))],
        vec![bb(
            0,
            vec![
                call(Some(LocalId(0)), "clone_item", vec![], (200, 204)),
                store(field_place(0, "kind"), int_op(2), (205, 209)),
            ],
            MirTerm::Return(Some(loc_op(0)), (0, 0)),
        )],
    ));
    assert!(
        mine_guard_dominance(&[m]).is_empty(),
        "factory returning mutated base object must not be mined as a missing guard"
    );
}
