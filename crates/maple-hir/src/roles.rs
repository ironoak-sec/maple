//! Declarative cross-language CST node classification for Ironoak grammars.
//!
//! Pure syntax-level role mapping grounded in Ironoak's real CST nonterminals
//! across all 11 CST-parsed languages (12 modes: Python, JS, TS, Java, C#,
//! PHP, PHP-only, Go, Rust, C, C++, Bash). Any structural or precedence wrapper
//! defaults to [`SyntaxRole::Transparent`] so it never drops child ASTs.

/// Universal syntactic role of an Ironoak CST node.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SyntaxRole {
    FnDecl,
    ClassDecl,
    Import,
    VarDecl,
    VarDeclarator,
    ParamList,
    Param,
    ArgList,
    Arg,
    Decorator,
    Block,
    If,
    Else,
    Switch,
    SwitchArm,
    Loop,
    Try,
    Catch,
    Finally,
    Return,
    Throw,
    Break,
    Continue,
    Assign,
    Binary,
    Unary,
    Ternary,
    Postfix,
    NewExpr,
    Closure,
    Cast,
    List,
    Map,
    Template,
    ShellCommand,
    ShellPipeline,
    ShellTest,
    StrLit,
    IntLit,
    FloatLit,
    BoolLit,
    NullLit,
    RegexLit,
    Ident,
    TypeNode,
    Transparent,
}

use SyntaxRole::*;

const ROLE_TABLES: &[(SyntaxRole, &str)] = &[
    (
        FnDecl,
        "function_definition function_declaration method_declaration constructor_declaration constructor_definition destructor_declaration destructor_definition function_item block_function_item const_function trait_method trait_method_declaration local_function_declaration operator_declaration operator_function_definition conversion_function_definition qualified_constructor_definition qualified_destructor_definition qualified_conversion_definition unqualified_conversion_definition object_method get_accessor set_accessor",
    ),
    (
        ClassDecl,
        "class_definition class_declaration class_specifier class_expression interface_declaration record_declaration enum_declaration enum_specifier enum_item struct_specifier struct_item union_specifier union_item trait_declaration trait_item impl_item type_declaration_bare file_type_declaration_bare member_type_declaration type_spec annotation_type_declaration",
    ),
    (
        Import,
        "import_declaration using_directive use_item preproc_include preprocessor_include include_expression extern_crate_item",
    ),
    (
        VarDecl,
        "variable_declaration var_statement local_declaration field_declaration property_declaration let_statement const_item static_item const_declaration var_declaration short_var_declaration condition_short_var_declaration declaration static_local_declaration preproc_def preprocessor_definition value_declaration",
    ),
    (
        VarDeclarator,
        "variable_declarator var_decl init_declarator field_declarator constant_spec variable_spec const_declaration_item property_declaration_item static_variable using_declarator",
    ),
    (
        ParamList,
        "parameters parameter_list definition_parameters prototype_parameters runtime_parameters lambda_parameters closure_parameters opt_params opt_primary_params optional_lambda_parameter_list typed_arrow_parameters receiver",
    ),
    (
        Param,
        "parameter parameter_declaration formal_parameter positional_only_parameter variadic_parameter lambda_parameter_item runtime_parameter typed_arrow_parameter untyped_arrow_parameter arrow_only_parameter typed_object_arrow_parameter untyped_rest_arrow_parameter setter_parameter typed_lambda_param simple_typed_lambda_param typed_receiver",
    ),
    (
        ArgList,
        "arguments argument_list new_args macro_argument_list",
    ),
    (
        Arg,
        "argument argument_item new_arg_item attributed_argument",
    ),
    (
        Decorator,
        "decorator decorators annotation annotations attribute attribute_section attribute_sections attribute_sections_nonempty attribute_group attribute_groups outer_attribute outer_attributes inner_attribute function_inner_attribute statement_attributes parameter_attributes modifiers modifiers_nonempty top_modifiers_nonempty class_modifiers member_modifiers function_qualifiers pub_visibility visibility",
    ),
    (
        Block,
        "block suite strict_suite statement_block compound_statement brace_group method_body member_body unsafe_block_expression async_block_expression const_block_expression try_block_expression",
    ),
    (
        If,
        "if_statement if_expression unmatched_if_statement open_if_statement matched_if_only",
    ),
    (
        Else,
        "else_clause elif_clauses elseif_clause alt_elseif_clause else_if_statement optional_else unmatched_optional_else if_tail",
    ),
    (
        Switch,
        "switch_statement switch_expression match_statement match_expression select_statement",
    ),
    (
        SwitchArm,
        "switch_clause switch_group switch_section switch_case switch_arm case_clause case_labeled_statement case_arm case_final_arm match_arm block_match_arm type_switch_clause communication_clause",
    ),
    (
        Loop,
        "for_statement unmatched_for_statement for_expression while_statement unmatched_while_statement while_expression do_statement loop_expression until_statement",
    ),
    (Try, "try_statement ms_try_statement with_statement"),
    (
        Catch,
        "catch_clause except_clause bare_except ms_except_clause",
    ),
    (Finally, "finally_clause ms_finally_clause"),
    (
        Return,
        "return_statement co_return_statement block_tail_return_expression match_arm_return_expression",
    ),
    (Throw, "throw_statement throw_expression"),
    (Break, "break_statement block_tail_break_expression"),
    (Continue, "continue_statement"),
    (
        Assign,
        "assignment assignment_statement condition_assignment_statement assignment_expression statement_assignment statement_assignment_expression condition_assignment_expression bare_match_assignment_expression top_assign s_assign assigned_operand named_expression stmt_named_expr reference_assignment leading_omitted_assignment arithmetic_assignment identifier_assignment",
    ),
    (
        Ternary,
        "conditional_expression statement_conditional_expression parenthesized_conditional_expression array_value_conditional_expression s_cond arithmetic_conditional",
    ),
    (
        Unary,
        "unary stmt_unary soft_stmt_unary unary_expression unconditional_unary_expression unary_not_pm s_unary s_unary_npm not_expression stmt_negation logical_not_expression assignment_logical_not_expression signed_number update_expression inc_dec_statement condition_inc_dec_statement increment_expression delete_expression sizeof_expression typeof_type_query clone_expression co_await_expression yield_expression yield_from_expression test_unary_expression top_unary condition_unary_expression statement_unary statement_unary_expression bare_match_unary_expression cast_unary arithmetic_unary assignment_unary_expression",
    ),
    (
        Postfix,
        "postfix stmt_postfix soft_stmt_postfix call_postfix postfix_expression statement_postfix_expression condition_postfix_expression bare_match_postfix_expression top_postfix top_dotable_postfix non_qual_postfix s_postfix s_nq_postfix expr_postfix cast_postfix cast_nq_postfix taggable_postfix_expression statement_taggable_postfix_expression call_expression statement_call_expression selector_expression field_expression subscript_expression index_expression index_list_expression slice_expression conditional_access_expression nullsafe_member_access non_null_expression statement_non_null_expression type_conversion_expression tagged_template_expression statement_tagged_template_expression qualified_name stmt_qualified_name any_qualified dotted_name path pat_dot_chain template_id_expression heredoc_postfix_expression clone_postfix_expression",
    ),
    (
        NewExpr,
        "new_expression qualified_object_creation dynamic_object_creation new_array_expr new_array_full new_array_init composite_literal named_composite_literal struct_expression compound_literal compound_literal_expression value_initialization_expression",
    ),
    (
        Closure,
        "lambda_expression lambda_nocond arrow_function pipe_arrow_function anonymous_function function_expression function_literal closure_expression borrowed_closure_expression condition_closure_expression condition_borrowed_closure_expression",
    ),
    (
        Cast,
        "cast_expression c_style_cast_expression statement_cast_expression condition_cast_expression bare_match_cast_expression top_cast satisfies_expression statement_satisfies_expression asserted_comparison_expression statement_asserted_compare",
    ),
    (
        List,
        "array_literal collection_expression tuple_expression initializer_list array_initializer set_items generator_expression",
    ),
    (
        Map,
        "object_literal statement_object_literal empty_object_literal candidate_object noncandidate_object dict_items",
    ),
    (
        Template,
        "formatted_string template_string double_quoted_string heredoc nowdoc adjacent_text_strings adjacent_bytes_strings concatenated_string command_substitution heredoc_command_substitution",
    ),
    (ShellCommand, "simple_command"),
    (ShellPipeline, "pipeline pipeline_stages"),
    (ShellTest, "extended_test test_atom"),
    (
        StrLit,
        "string string_literal character_literal single_quoted_string ansi_c_string raw_string",
    ),
    (IntLit, "number number_literal integer integer_literal"),
    (FloatLit, "float float_literal"),
    (BoolLit, "true false True False TRUE FALSE"),
    (NullLit, "null None nil NULL nullptr undefined"),
    (RegexLit, "regular_expression regex_pattern"),
    (
        Ident,
        "identifier identifier_token ordinary_identifier type_identifier variable_name this self super base keyword_self keyword_this variable_expansion parameter_expansion heredoc_parameter_expansion preprocessor_identifier",
    ),
    (
        TypeNode,
        "type type_specifier unann_type primitive_type predefined_type class_type qualified_type pointer_type slice_type array_type map_type channel_type type_path type_arguments type_parameters generic_parameters optional_return_type return_type trailing_return_type optional_type member_type non_tuple_type type_descriptor cast_type declaration_type_specifier parameter_type_specifier declaration_specifiers",
    ),
];

const BIN_EXACT: &str = "sum product shift comparison bitwise_or bitwise_xor bitwise_and or_expression and_expression relational_io and_or s_add s_mul s_eq s_rel s_rel_io s_and s_or s_band s_bor s_bxor s_shift top_add top_mul top_compare top_comparable top_and top_or top_bit_and top_bit_or top_bit_xor top_shift";
const BIN_PFX: &str = "stmt_sum stmt_product stmt_shift stmt_compare stmt_conj stmt_disj stmt_bit_ soft_stmt_ arithmetic_ test_or_ test_and_";
const BIN_SFX: &str = "_or_expression _and_expression _xor_expression equality_expression comparison_expression relational_expression relational_io_expression shift_expression additive_expression multiplicative_expression nullish_expression null_coalescing_expression pipe_expression power_expression instanceof_expression range_expression statement_logical_or statement_logical_and statement_equality statement_compare statement_relational statement_additive statement_multiply";

#[inline]
pub(crate) fn in_words(table: &str, needle: &str) -> bool {
    table.split_ascii_whitespace().any(|w| w == needle)
}

/// Classifies an Ironoak CST node kind into its universal [`SyntaxRole`].
pub fn classify_role(lang: &str, kind: &str) -> SyntaxRole {
    match (lang, kind) {
        ("bash", "case_statement") => return Switch,
        ("bash", "assignment") => return Assign,
        ("javascript" | "typescript", "declaration") => return Transparent,
        ("go", "type_assertion") => return Postfix,
        ("typescript" | "javascript", "type_assertion") => return Cast,
        ("c" | "cpp", "case_statement") => return SwitchArm,
        _ => {}
    }
    for &(role, kinds) in ROLE_TABLES {
        if in_words(kinds, kind) {
            return role;
        }
    }
    if in_words(BIN_EXACT, kind)
        || BIN_PFX
            .split_ascii_whitespace()
            .any(|p| kind.starts_with(p))
        || BIN_SFX.split_ascii_whitespace().any(|s| kind.ends_with(s))
    {
        return Binary;
    }
    Transparent
}
