#ifndef MAPLE_H
#define MAPLE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define MAPLE_ABI_VERSION 3u

/* Status codes */
#define MAPLE_OK            0
#define MAPLE_ERR_BAD_ABI  -1
#define MAPLE_ERR_NULL_PTR -2
#define MAPLE_ERR_LINE_CAP -4

/* MapleNeedle::flags */
#define MAPLE_NEEDLE_CASE_INSENSITIVE 1u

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

typedef struct MapleNeedle {
    uint8_t  bytes[8];  /* offset 0  */
    uint8_t  len;       /* offset 8  */
    uint8_t  bit_index; /* offset 9  */
    uint16_t flags;     /* offset 10 */
    uint32_t pad;       /* offset 12 */
} MapleNeedle;          /* size 16   */

/* Assembly Runtime Entrypoints */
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

#ifdef __cplusplus
}
#endif

#endif /* MAPLE_H */
