#include <stdint.h>
typedef struct {
    int32_t x;
    int32_t y;
    char name[8];
    struct { int32_t flag; } extra;
} point_t;
