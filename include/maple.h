#ifndef MAPLE_H
#define MAPLE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define MAPLE_ABI_VERSION 3u
#define MAPLE_NO_BLOCK    0xFFFFFFFFu
#define MAPLE_NO_ORIGIN   0xFFFFFFFFu
#define MAPLE_MAX_PARAMS  8u
#define MAPLE_ARG_NONE    0xFFu

/* Status codes */
#define MAPLE_OK           0
#define MAPLE_ERR_BAD_ABI -1
#define MAPLE_ERR_NULL_PTR -2
#define MAPLE_ERR_HIT_CAP -3
#define MAPLE_ERR_LINE_CAP -4
#define MAPLE_ERR_BAD_CFG -5
#define MAPLE_ERR_KEY_CAP -6

/* ConstTag encoding (bits 56..63 of MapleSlot.val) */
#define MAPLE_CONST_UNINIT 0u
#define MAPLE_CONST_INT    1u
#define MAPLE_CONST_STR    2u
#define MAPLE_CONST_TOP    3u

/* Micro-IR Opcodes */
#define MAPLE_OP_NOP                 0u
#define MAPLE_OP_SOURCE              1u
#define MAPLE_OP_COPY                2u
#define MAPLE_OP_MERGE               3u
#define MAPLE_OP_SANITIZE            4u
#define MAPLE_OP_KILL                5u
#define MAPLE_OP_CONST_BINOP         6u
#define MAPLE_OP_BRANCH_CONST        7u
#define MAPLE_OP_GUARD_SANITIZE      8u
#define MAPLE_OP_STORE_KEY           9u
#define MAPLE_OP_LOAD_KEY            10u
#define MAPLE_OP_SINK                11u
#define MAPLE_OP_CALL_SUMMARY        12u
#define MAPLE_OP_ARG                 13u
#define MAPLE_OP_RETURN              14u
#define MAPLE_OP_STORE_FIELD_SUMMARY 15u
#define MAPLE_OP_CHARSET_INTERSECT   16u
#define MAPLE_OP_CHARSET_GUARD       17u
#define MAPLE_OP_CHARSET_SINK        18u
#define MAPLE_OP_TYPESTATE           19u
#define MAPLE_OP_INT_CHECK           20u

#define MAPLE_TS_OP_SET   0u
#define MAPLE_TS_OP_CLEAR 1u
#define MAPLE_TS_OP_CHECK 2u

#define MAPLE_INT_CHECK_NONZERO   0u
#define MAPLE_INT_CHECK_IN_BOUNDS 1u
#define MAPLE_INT_CHECK_SIZE_LE   2u
#define MAPLE_INT_CHECK_I32_RANGE 3u

/* Typestate bits (within ALL_TYPESTATE_BITS = 0x000FFFF000000000ULL) */
#define MAPLE_TS_FREED            (1ULL << 41)
#define MAPLE_TS_FIXED_BUF        (1ULL << 45)
#define MAPLE_HAZ_MEM_OOB         (1ULL << 46)
#define MAPLE_TS_ALLOCATED        (1ULL << 47)
#define MAPLE_TS_PTR_OFFSET       (1ULL << 48)

/* MapleSummaryEdge::pad edge flag bits */
#define MAPLE_EDGE_FLAG_CONDITIONAL_CALL 1u

#if defined(_MSC_VER)
#define MAPLE_ALIGN16 __declspec(align(16))
#elif defined(__GNUC__) || defined(__clang__)
#define MAPLE_ALIGN16 __attribute__((aligned(16)))
#else
#define MAPLE_ALIGN16
#endif

typedef struct MAPLE_ALIGN16 MapleCharSet128 {
    uint64_t lo; /* offset 0: ASCII 0x00..=0x3F */
    uint64_t hi; /* offset 8: ASCII 0x40..=0x7F */
} MapleCharSet128; /* size 16 */

typedef struct MAPLE_ALIGN16 MapleSlot {
    uint64_t        taint;   /* offset 0  */
    int64_t         val;     /* offset 8  */
    MapleCharSet128 charset; /* offset 16 */
} MapleSlot;                 /* size 32   */

typedef struct MapleInst {
    uint8_t  op;    /* offset 0  */
    uint8_t  aux;   /* offset 1  */
    uint16_t dst;   /* offset 2  */
    uint16_t src1;  /* offset 4  */
    uint16_t src2;  /* offset 6  */
    uint64_t imm;   /* offset 8  */
} MapleInst;        /* size 16   */

typedef struct MapleBlock {
    uint32_t inst_start; /* offset 0  */
    uint32_t inst_len;   /* offset 4  */
    uint32_t succ_true;  /* offset 8  */
    uint32_t succ_false; /* offset 12 */
} MapleBlock;            /* size 16   */

typedef struct MapleKeyEntry {
    uint32_t obj_id;     /* offset 0  */
    uint32_t occupied;   /* offset 4  */
    uint64_t key_hash;   /* offset 8  */
    uint64_t taint;      /* offset 16 */
    uint64_t charset_lo; /* offset 24 */
    uint64_t charset_hi; /* offset 32 */
} MapleKeyEntry;         /* size 40   */

typedef struct MapleHit {
    uint32_t rule_id;     /* offset 0  */
    uint32_t inst_idx;    /* offset 4  */
    uint32_t var_id;      /* offset 8  */
    uint32_t origin_inst; /* offset 12 */
    uint64_t taint_mask;  /* offset 16 */
    uint64_t sink_mask;   /* offset 24 */
    uint64_t charset_lo;  /* offset 32 */
    uint64_t charset_hi;  /* offset 40 */
} MapleHit;               /* size 48   */

typedef struct MapleFuncSummary {
    uint64_t        param_to_ret[8];        /* offset 0   */
    uint64_t        param_to_sink[8];       /* offset 64  */
    uint32_t        sink_rule_id[8];        /* offset 128 */
    uint64_t        ret_sources;            /* offset 160 */
    uint64_t        guard_clear_mask;       /* offset 168 */
    uint64_t        param_to_receiver;      /* offset 176 */
    uint32_t        flags;                  /* offset 184 */
    uint32_t        num_params;             /* offset 188 */
    MapleCharSet128 param_charset_out[8];   /* offset 192 */
    uint64_t        param_typestate_out[8]; /* offset 320 */
} MapleFuncSummary;                         /* size 384   */

typedef struct MapleSummaryEdge {
    uint32_t caller_idx;             /* offset 0  */
    uint32_t callee_idx;             /* offset 4  */
    uint8_t  arg_param_map[8];       /* offset 8  */
    uint32_t ret_reaches_caller_ret; /* offset 16 */
    uint32_t pad;                    /* offset 20: edge flags (bit 0 = MAPLE_EDGE_FLAG_CONDITIONAL_CALL) */
    uint64_t arg_sanitize_mask;      /* offset 24 */
} MapleSummaryEdge;                  /* size 32   */

typedef struct MapleSolveCtx {
    uint32_t                abi_version;       /* offset 0   */
    uint32_t                num_blocks;        /* offset 4   */
    uint32_t                num_vars;          /* offset 8   */
    uint32_t                num_insts;         /* offset 12  */
    const MapleBlock*       blocks;            /* offset 16  */
    const MapleInst*        insts;             /* offset 24  */
    const MapleFuncSummary* summaries;         /* offset 32  */
    uint32_t                num_summaries;     /* offset 40  */
    uint32_t                max_iters;         /* offset 44  */
    MapleSlot*              in_states;         /* offset 48  */
    MapleSlot*              out_states;        /* offset 56  */
    uint32_t*               origins;           /* offset 64  */
    uint8_t*                block_reach;       /* offset 72  */
    MapleKeyEntry*          key_table;         /* offset 80  */
    uint32_t                key_cap;           /* offset 88  */
    uint32_t                hit_cap;           /* offset 92  */
    MapleHit*               hits;              /* offset 96  */
    uint32_t                hit_count;         /* offset 104 */
    uint32_t                iters_run;         /* offset 108 */
    MapleFuncSummary*       out_summary;       /* offset 112 */
    const MapleCharSet128*  charset_masks;     /* offset 120 */
    uint32_t                num_charset_masks; /* offset 128 */
    uint32_t                pad_v2;            /* offset 132 */
    uint64_t                reserved;          /* offset 136 */
} MapleSolveCtx;                               /* size 144   */

#define MAPLE_MNET_INPUT_DIM   512u
#define MAPLE_MNET_HIDDEN_DIM  32u
#define MAPLE_MNET_NUM_CLASSES 24u

/* MNET0003 Graph + Structural API Role Model (768 -> 32 -> 28) */
#define MAPLE_MNET_V3_INPUT_DIM               768u
#define MAPLE_MNET_V3_NUM_CLASSES             28u
#define MAPLE_MNET_CLS_ASSERTION_GUARD        24u
#define MAPLE_MNET_CLS_FRAMEWORK_SINK_WRAPPER 25u
#define MAPLE_MNET_CLS_NULLABLE_CONTRACT      26u
#define MAPLE_MNET_CLS_NONNULL_CONTRACT       27u

/* MNET0003 Distributional Config/Secret Anomaly Model (256 -> 32 -> 3) */
#define MAPLE_MNET_CFG_INPUT_DIM              256u
#define MAPLE_MNET_CFG_NUM_CLASSES            3u
#define MAPLE_MNET_CFG_BENIGN_SCHEMA          0u
#define MAPLE_MNET_CFG_HARDCODED_SECRET       1u
#define MAPLE_MNET_CFG_PLACEHOLDER_REF        2u

typedef struct MapleMnetView {
    const int8_t*  w1;          /* offset 0  */
    const int32_t* b1;          /* offset 8  */
    const int8_t*  w2;          /* offset 16 */
    const int32_t* b2;          /* offset 24 */
    uint32_t       input_dim;   /* offset 32 */
    uint32_t       hidden_dim;  /* offset 36 */
    uint32_t       num_classes; /* offset 40 */
    uint32_t       shift1;      /* offset 44 */
} MapleMnetView;                /* size 48   */

typedef struct MapleNeedle {
    uint8_t  bytes[8];  /* offset 0  */
    uint8_t  len;       /* offset 8  */
    uint8_t  bit_index; /* offset 9  */
    uint16_t flags;     /* offset 10 */
    uint32_t pad;       /* offset 12 */
} MapleNeedle;          /* size 16   */

/* Assembly Runtime Entrypoints */
int32_t maple_solve_cfg(MapleSolveCtx* ctx);
int32_t maple_compose_summaries(
    const MapleSummaryEdge* edges,
    uint32_t num_edges,
    MapleFuncSummary* summaries,
    uint32_t num_funcs
);
int32_t maple_index_lines(
    const uint8_t* src,
    size_t len,
    uint32_t* out_offsets,
    size_t cap,
    size_t* out_count
);
int32_t maple_scan_bytes(
    const uint8_t* src,
    size_t len,
    const MapleNeedle* needles,
    size_t num_needles,
    uint64_t* out_mask
);
int32_t maple_infer_int8(
    const MapleMnetView* model,
    const uint16_t* features,
    uint32_t num_features,
    int32_t* out_logits
);

#ifdef __cplusplus
}
#endif

#endif /* MAPLE_H */
