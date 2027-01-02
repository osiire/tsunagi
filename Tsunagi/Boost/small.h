// Made by tests/boost/headers.py from the `lean.h` of Lean, which is under the Apache License 2.0 (Copyright (c) 2018 Microsoft Corporation). Not changed by hand.
INL size_t small_bool_to_isize(uint8_t a) { return (size_t)(ptrdiff_t)a; }
INL uint16_t small_bool_to_int16(uint8_t a) { return (uint16_t)(int16_t)a; }
INL uint32_t small_bool_to_int32(uint8_t a) { return (uint32_t)(int32_t)a; }
INL uint64_t small_bool_to_int64(uint8_t a) { return (uint64_t)(int64_t)a; }
INL uint8_t small_bool_to_int8(uint8_t a) { return (uint8_t)(int8_t)a; }
INL uint16_t small_bool_to_uint16(uint8_t a) { return (uint16_t)a; }
INL uint32_t small_bool_to_uint32(uint8_t a) { return (uint32_t)a; }
INL uint64_t small_bool_to_uint64(uint8_t a) { return (uint64_t)a; }
INL uint8_t small_bool_to_uint8(uint8_t a) { return a; }
INL size_t small_bool_to_usize(uint8_t a) { return (size_t)a; }
INL float small_float32_add(float a, float b) { return a + b; }
INL uint8_t small_float32_beq(float a, float b) { return a == b; }
INL uint8_t small_float32_decLe(float a, float b) { return a <= b; }
INL uint8_t small_float32_decLt(float a, float b) { return a < b; }
INL float small_float32_div(float a, float b) { return a / b; }
INL float small_float32_maximum(float a, float b) {
#if __has_builtin(__builtin_elementwise_maximum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_maximum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}
INL float small_float32_maximum_number(float a, float b) {
#if __has_builtin(__builtin_elementwise_maximumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_maximumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}
INL float small_float32_minimum(float a, float b) {
#if __has_builtin(__builtin_elementwise_minimum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_minimum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}
INL float small_float32_minimum_number(float a, float b) {
#if __has_builtin(__builtin_elementwise_minimumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_minimumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}
INL float small_float32_mul(float a, float b) { return a * b; }
INL float small_float32_negate(float a) { return -a; }
INL float small_float32_sub(float a, float b) { return a - b; }
INL double small_float32_to_float(float a) { return (double)a; }
INL size_t small_float32_to_isize(float a) {
    if (sizeof(size_t) == sizeof(uint64_t)) {
        ptrdiff_t result;
        if (small_float32_isnan(a)) result = 0;
        else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (ptrdiff_t)a : INT64_MAX) : INT64_MIN;
        return (size_t)result;
    } else {
        ptrdiff_t result;
        if (small_float32_isnan(a)) result = 0;
        else result = -2147483649. < a ? (a < 2147483648. ? (ptrdiff_t)a : INT32_MAX) : INT32_MIN;
        return (size_t)result;
    }
}
INL uint16_t small_float32_to_int16(float a) {
    int16_t result;
    if (small_float32_isnan(a)) result = 0;
    else result = -32769. < a ? (a < 32768. ? (int16_t)a : INT16_MAX) : INT16_MIN;
    return (uint16_t)result;
}
INL uint32_t small_float32_to_int32(float a) {
    int32_t result;
    if (small_float32_isnan(a)) result = 0;
    else result = -2147483649. < a ? (a < 2147483648. ? (int32_t)a : INT32_MAX) : INT32_MIN;
    return (uint32_t)result;
}
INL uint64_t small_float32_to_int64(float a) {
    int64_t result;
    if (small_float32_isnan(a)) result = 0;
    else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (int64_t)a : INT64_MAX) : INT64_MIN;
    return (uint64_t)result;
}
INL uint8_t small_float32_to_int8(float a) {
    int8_t result;
    if (small_float32_isnan(a)) result = 0;
    else result = -129. < a ? (a < 128. ? (int8_t)a : INT8_MAX) : INT8_MIN;
    return (uint8_t)result;
}
INL uint16_t small_float32_to_uint16(float a) {
    return 0. <= a ? (a < 65536. ? (uint16_t)a : UINT16_MAX) : 0;
}
INL uint32_t small_float32_to_uint32(float a) {
    return 0. <= a ? (a < 4294967296. ? (uint32_t)a : UINT32_MAX) : 0;
}
INL uint64_t small_float32_to_uint64(float a) {
    return 0. <= a ? (a < 18446744073709551616. ? (uint64_t)a : UINT64_MAX) : 0;
}
INL uint8_t small_float32_to_uint8(float a) {
    return 0. <= a ? (a < 256. ? (uint8_t)a : UINT8_MAX) : 0;
}
INL size_t small_float32_to_usize(float a) {
    if (sizeof(size_t) == sizeof(uint64_t)) // NOLINT
        return (size_t) small_float32_to_uint64(a); // NOLINT
    else
        return (size_t) small_float32_to_uint32(a); // NOLINT
}
INL double small_float_add(double a, double b) { return a + b; }
INL uint8_t small_float_beq(double a, double b) { return a == b; }
INL uint8_t small_float_decLe(double a, double b) { return a <= b; }
INL uint8_t small_float_decLt(double a, double b) { return a < b; }
INL double small_float_div(double a, double b) { return a / b; }
INL double small_float_maximum(double a, double b) {
#if __has_builtin(__builtin_elementwise_maximum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_maximum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}
INL double small_float_maximum_number(double a, double b) {
#if __has_builtin(__builtin_elementwise_maximumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fmaximum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_maximumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? b : a;
    return a > b ? a : b;
#endif
}
INL double small_float_minimum(double a, double b) {
#if __has_builtin(__builtin_elementwise_minimum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum`, but it will be a while until
    // we can assume that this is available
    return __builtin_elementwise_minimum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b))
        return a + b;
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}
INL double small_float_minimum_number(double a, double b) {
#if __has_builtin(__builtin_elementwise_minimumnum)
    // This path is taken when building Lean with our bundled LLVM toolchain, so you get this in
    // all nightlies and release builds.
    //
    // This function is also part of the C23 standard as `fminimum_num`, but it will be a while
    // until we can assume that this is available
    return __builtin_elementwise_minimumnum(a, b);
#else
    // This is a fallback path taken if you build Lean using your system compiler and it does not
    // have the intrinsic above (i.e. your compiler is an older Clang or a different C compiler)
    if (isnan(a) || isnan(b)) {
        if (isnan(a) && isnan(b))
            return a + b;
        (void)(a == b);
        return isnan(a) ? b : a;
    }
    if (a == b)
        return signbit(a) ? a : b;
    return a < b ? a : b;
#endif
}
INL double small_float_mul(double a, double b) { return a * b; }
INL double small_float_negate(double a) { return -a; }
INL double small_float_sub(double a, double b) { return a - b; }
INL float small_float_to_float32(double a) { return (float)a; }
INL size_t small_float_to_isize(double a) {
    if (sizeof(size_t) == sizeof(uint64_t)) {
        ptrdiff_t result;
        if (small_float_isnan(a)) result = 0;
        else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (ptrdiff_t)a : INT64_MAX) : INT64_MIN;
        return (size_t)result;
    } else {
        ptrdiff_t result;
        if (small_float_isnan(a)) result = 0;
        else result = -2147483649. < a ? (a < 2147483648. ? (ptrdiff_t)a : INT32_MAX) : INT32_MIN;
        return (size_t)result;
    }
}
INL uint16_t small_float_to_int16(double a) {
    int16_t result;
    if (small_float_isnan(a)) result = 0;
    else result = -32769. < a ? (a < 32768. ? (int16_t)a : INT16_MAX) : INT16_MIN;
    return (uint16_t)result;
}
INL uint32_t small_float_to_int32(double a) {
    int32_t result;
    if (small_float_isnan(a)) result = 0;
    else result = -2147483649. < a ? (a < 2147483648. ? (int32_t)a : INT32_MAX) : INT32_MIN;
    return (uint32_t)result;
}
INL uint64_t small_float_to_int64(double a) {
    int64_t result;
    if (small_float_isnan(a)) result = 0;
    else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (int64_t)a : INT64_MAX) : INT64_MIN;
    return (uint64_t)result;
}
INL uint8_t small_float_to_int8(double a) {
    int8_t result;
    if (small_float_isnan(a)) result = 0;
    else result = -129. < a ? (a < 128. ? (int8_t)a : INT8_MAX) : INT8_MIN;
    return (uint8_t)result;
}
INL uint16_t small_float_to_uint16(double a) {
    return 0. <= a ? (a < 65536. ? (uint16_t)a : UINT16_MAX) : 0;
}
INL uint32_t small_float_to_uint32(double a) {
    return 0. <= a ? (a < 4294967296. ? (uint32_t)a : UINT32_MAX) : 0;
}
INL uint64_t small_float_to_uint64(double a) {
    return 0. <= a ? (a < 18446744073709551616. ? (uint64_t)a : UINT64_MAX) : 0;
}
INL uint8_t small_float_to_uint8(double a) {
    return 0. <= a ? (a < 256. ? (uint8_t)a : UINT8_MAX) : 0;
}
INL size_t small_float_to_usize(double a) {
    if (sizeof(size_t) == sizeof(uint64_t)) // NOLINT
        return (size_t) small_float_to_uint64(a); // NOLINT
    else
        return (size_t) small_float_to_uint32(a); // NOLINT
}
INL size_t small_isize_abs(size_t a) {
    // do not cast to `ptrdiff_t` to negate, as there underflow is undefined behavior
    return (ptrdiff_t)a < 0 ? -a : a;
}
INL size_t small_isize_add(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return a1 + a2;
}
INL size_t small_isize_complement(size_t a) {
    ptrdiff_t arg = (ptrdiff_t)a;

    return (size_t)(~arg);
}
INL uint8_t small_isize_dec_eq(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs == rhs;
}
INL uint8_t small_isize_dec_le(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs <= rhs;
}
INL uint8_t small_isize_dec_lt(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return lhs < rhs;
}
INL size_t small_isize_div(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;
    if (rhs == 0) return 0;
    // Check for overflow: PTRDIFF_MIN / -1 would trap on x86 idiv
    if (lhs == PTRDIFF_MIN && rhs == -1) return (size_t)PTRDIFF_MIN;
    return (size_t)(lhs / rhs);
}
INL size_t small_isize_land(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs & rhs);
}
INL size_t small_isize_lor(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs | rhs);
}
INL size_t small_isize_mod(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;
    if (rhs == 0) return (size_t)lhs;
    // Check for overflow: PTRDIFF_MIN / -1 would trap on x86 idiv
    if (lhs == PTRDIFF_MIN && rhs == -1) return 0;
    return (size_t)(lhs % rhs);
}
INL size_t small_isize_mul(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}
INL size_t small_isize_neg(size_t a) {
    // do not cast to `ptrdiff_t`, as there underflow is undefined behavior
    return -a;
}
INL size_t small_isize_shift_left(size_t a1, size_t a2) {
    ptrdiff_t size = sizeof(ptrdiff_t) * 8;
    ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

    // do not cast to `int64_t`, as there negative `a1` is undefined behavior
    return a1 << (size_t)rhs;
}
INL size_t small_isize_shift_right(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t size = sizeof(ptrdiff_t) * 8;
    ptrdiff_t rhs = (((ptrdiff_t)a2 % size) + size) % size; // this is smod

    return (size_t)(lhs >> rhs);
}
INL size_t small_isize_sub(size_t a1, size_t a2) {
    // do not cast to `ptrdiff_t`, as there overflow is undefined behavior
    return a1 - a2;
}
INL double small_isize_to_float(size_t a) { return (double)(ptrdiff_t) a; }
INL float small_isize_to_float32(size_t a) { return (float)(ptrdiff_t) a; }
INL uint16_t small_isize_to_int16(size_t a) { return (uint16_t)(int16_t)(ptrdiff_t)a; }
INL uint32_t small_isize_to_int32(size_t a) { return (uint32_t)(int32_t)(ptrdiff_t)a; }
INL uint64_t small_isize_to_int64(size_t a) { return (uint64_t)(int64_t)(ptrdiff_t)a; }
INL uint8_t small_isize_to_int8(size_t a) { return (uint8_t)(int8_t)(ptrdiff_t)a; }
INL size_t small_isize_xor(size_t a1, size_t a2) {
    ptrdiff_t lhs = (ptrdiff_t)a1;
    ptrdiff_t rhs = (ptrdiff_t)a2;

    return (size_t)(lhs ^ rhs);
}
INL uint16_t small_int16_abs(uint16_t a) {
    // do not cast to `int16_t` to negate, as there underflow is undefined behavior
    return (int16_t)a < 0 ? -a : a;
}
INL uint16_t small_int16_add(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return a1 + a2;
}
INL uint16_t small_int16_complement(uint16_t a) {
    int16_t arg = (int16_t)a;

    return (uint16_t)(~arg);
}
INL uint8_t small_int16_dec_eq(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs == rhs;
}
INL uint8_t small_int16_dec_le(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs <= rhs;
}
INL uint8_t small_int16_dec_lt(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return lhs < rhs;
}
INL uint16_t small_int16_div(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;
    if (rhs == 0) return 0;
    // Widen to 32-bit to avoid x86 idiv overflow trap on INT16_MIN / -1
    return (uint16_t)((int32_t)lhs / (int32_t)rhs);
}
INL uint16_t small_int16_land(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs & rhs);
}
INL uint16_t small_int16_lor(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs | rhs);
}
INL uint16_t small_int16_mod(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;
    if (rhs == 0) return (uint16_t)lhs;
    // Widen to 32-bit to avoid x86 idiv overflow trap on INT16_MIN % -1
    return (uint16_t)((int32_t)lhs % (int32_t)rhs);
}
INL uint16_t small_int16_mul(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}
INL uint16_t small_int16_neg(uint16_t a) {
    // do not cast to `int16_t`, as there underflow is undefined behavior
    return -a;
}
INL uint16_t small_int16_shift_left(uint16_t a1, uint16_t a2) {
    int16_t rhs = (((int16_t)a2 % 16) + 16) % 16; // this is smod 16

    // do not cast to `int16_t`, as there negative `a1` is undefined behavior
    return a1 << (uint16_t)rhs;
}
INL uint16_t small_int16_shift_right(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (((int16_t)a2 % 16) + 16) % 16; // this is smod 16

    return (uint16_t)(lhs >> rhs);
}
INL uint16_t small_int16_sub(uint16_t a1, uint16_t a2) {
    // do not cast to `int16_t`, as there overflow is undefined behavior
    return a1 - a2;
}
INL double small_int16_to_float(uint16_t a) { return (double)(int16_t) a; }
INL float small_int16_to_float32(uint16_t a) { return (float)(int16_t) a; }
INL size_t small_int16_to_isize(uint16_t a) { return (size_t)(ptrdiff_t)(int16_t)a; }
INL uint32_t small_int16_to_int32(uint16_t a) { return (uint32_t)(int32_t)(int16_t)a; }
INL uint64_t small_int16_to_int64(uint16_t a) { return (uint64_t)(int64_t)(int16_t)a; }
INL uint8_t small_int16_to_int8(uint16_t a) { return (uint8_t)(int8_t)(int16_t)a; }
INL uint16_t small_int16_xor(uint16_t a1, uint16_t a2) {
    int16_t lhs = (int16_t)a1;
    int16_t rhs = (int16_t)a2;

    return (uint16_t)(lhs ^ rhs);
}
INL uint32_t small_int32_abs(uint32_t a) {
    // do not cast to `int32_t` to negate, as there underflow is undefined behavior
    return (int32_t)a < 0 ? -a : a;
}
INL uint32_t small_int32_add(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return a1 + a2;
}
INL uint32_t small_int32_complement(uint32_t a) {
    int32_t arg = (int32_t)a;

    return (uint32_t)(~arg);
}
INL uint8_t small_int32_dec_eq(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs == rhs;
}
INL uint8_t small_int32_dec_le(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs <= rhs;
}
INL uint8_t small_int32_dec_lt(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return lhs < rhs;
}
INL uint32_t small_int32_div(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;
    if (rhs == 0) return 0;
    // Widen to 64-bit to avoid x86 idiv overflow trap on INT32_MIN / -1
    return (uint32_t)((int64_t)lhs / (int64_t)rhs);
}
INL uint32_t small_int32_land(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs & rhs);
}
INL uint32_t small_int32_lor(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs | rhs);
}
INL uint32_t small_int32_mod(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;
    if (rhs == 0) return (uint32_t)lhs;
    // Widen to 64-bit to avoid x86 idiv overflow trap on INT32_MIN % -1
    return (uint32_t)((int64_t)lhs % (int64_t)rhs);
}
INL uint32_t small_int32_mul(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}
INL uint32_t small_int32_neg(uint32_t a) {
    // do not cast to `int32_t`, as there underflow is undefined behavior
    return -a;
}
INL uint32_t small_int32_shift_left(uint32_t a1, uint32_t a2) {
    int32_t rhs = (((int32_t)a2 % 32) + 32) % 32; // this is smod 32

    // do not cast to `int32_t`, as there negative `a1` is undefined behavior
    return a1 << (uint32_t)rhs;
}
INL uint32_t small_int32_shift_right(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (((int32_t)a2 % 32) + 32) % 32; // this is smod 32

    return (uint32_t)(lhs >> rhs);
}
INL uint32_t small_int32_sub(uint32_t a1, uint32_t a2) {
    // do not cast to `int32_t`, as there overflow is undefined behavior
    return a1 - a2;
}
INL double small_int32_to_float(uint32_t a) { return (double)(int32_t) a; }
INL float small_int32_to_float32(uint32_t a) { return (float)(int32_t) a; }
INL size_t small_int32_to_isize(uint32_t a) { return (size_t)(ptrdiff_t)(int32_t)a; }
INL uint16_t small_int32_to_int16(uint32_t a) { return (uint16_t)(int16_t)(int32_t)a; }
INL uint64_t small_int32_to_int64(uint32_t a) { return (uint64_t)(int64_t)(int32_t)a; }
INL uint8_t small_int32_to_int8(uint32_t a) { return (uint8_t)(int8_t)(int32_t)a; }
INL uint32_t small_int32_xor(uint32_t a1, uint32_t a2) {
    int32_t lhs = (int32_t)a1;
    int32_t rhs = (int32_t)a2;

    return (uint32_t)(lhs ^ rhs);
}
INL uint64_t small_int64_abs(uint64_t a) {
    // do not cast to `int32_t` to negate, as there underflow is undefined behavior
    return (int64_t)a < 0 ? -a : a;
}
INL uint64_t small_int64_add(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return a1 + a2;
}
INL uint64_t small_int64_complement(uint64_t a) {
    int64_t arg = (int64_t)a;

    return (uint64_t)(~arg);
}
INL uint8_t small_int64_dec_eq(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs == rhs;
}
INL uint8_t small_int64_dec_le(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs <= rhs;
}
INL uint8_t small_int64_dec_lt(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return lhs < rhs;
}
INL uint64_t small_int64_div(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;
    if (rhs == 0) return 0;
    // Check for overflow: INT64_MIN / -1 would trap on x86 idiv
    if (lhs == INT64_MIN && rhs == -1) return (uint64_t)INT64_MIN;
    return (uint64_t)(lhs / rhs);
}
INL uint64_t small_int64_land(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs & rhs);
}
INL uint64_t small_int64_lor(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs | rhs);
}
INL uint64_t small_int64_mod(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;
    if (rhs == 0) return (uint64_t)lhs;
    // Check for overflow: INT64_MIN % -1 would trap on x86 idiv
    if (lhs == INT64_MIN && rhs == -1) return 0;
    return (uint64_t)(lhs % rhs);
}
INL uint64_t small_int64_mul(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}
INL uint64_t small_int64_neg(uint64_t a) {
    // do not cast to `int64_t`, as there underflow is undefined behavior
    return -a;
}
INL uint64_t small_int64_shift_left(uint64_t a1, uint64_t a2) {
    int64_t rhs = (((int64_t)a2 % 64) + 64) % 64; // this is smod 64

    // do not cast to `int64_t`, as there negative `a1` is undefined behavior
    return a1 << (uint64_t)rhs;
}
INL uint64_t small_int64_shift_right(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (((int64_t)a2 % 64) + 64) % 64; // this is smod 64

    return (uint64_t)(lhs >> rhs);
}
INL uint64_t small_int64_sub(uint64_t a1, uint64_t a2) {
    // do not cast to `int64_t`, as there overflow is undefined behavior
    return a1 - a2;
}
INL double small_int64_to_float(uint64_t a) { return (double)(int64_t) a; }
INL float small_int64_to_float32(uint64_t a) { return (float)(int64_t) a; }
INL size_t small_int64_to_isize(uint64_t a) { return (size_t)(ptrdiff_t)(int64_t)a; }
INL uint16_t small_int64_to_int16(uint64_t a) { return (uint16_t)(int16_t)(int64_t)a; }
INL uint32_t small_int64_to_int32(uint64_t a) { return (uint32_t)(int32_t)(int64_t)a; }
INL uint8_t small_int64_to_int8(uint64_t a) { return (uint8_t)(int8_t)(int64_t)a; }
INL uint64_t small_int64_xor(uint64_t a1, uint64_t a2) {
    int64_t lhs = (int64_t)a1;
    int64_t rhs = (int64_t)a2;

    return (uint64_t)(lhs ^ rhs);
}
INL uint8_t small_int8_abs(uint8_t a) {
    // do not cast to `int8_t` to negate, as there underflow is undefined behavior
    return (int8_t)a < 0 ? -a : a;
}
INL uint8_t small_int8_add(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return a1 + a2;
}
INL uint8_t small_int8_complement(uint8_t a) {
    int8_t arg = (int8_t)a;

    return (uint8_t)(~arg);
}
INL uint8_t small_int8_dec_eq(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs == rhs;
}
INL uint8_t small_int8_dec_le(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs <= rhs;
}
INL uint8_t small_int8_dec_lt(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return lhs < rhs;
}
INL uint8_t small_int8_div(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;
    if (rhs == 0) return 0;
    // Widen to 16-bit to avoid x86 idiv overflow trap on INT8_MIN / -1
    return (uint8_t)((int16_t)lhs / (int16_t)rhs);
}
INL uint8_t small_int8_land(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs & rhs);
}
INL uint8_t small_int8_lor(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs | rhs);
}
INL uint8_t small_int8_mod(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;
    if (rhs == 0) return (uint8_t)lhs;
    // Widen to 16-bit to avoid x86 idiv overflow trap on INT8_MIN % -1
    return (uint8_t)((int16_t)lhs % (int16_t)rhs);
}
INL uint8_t small_int8_mul(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return 1U * a1 * a2;
}
INL uint8_t small_int8_neg(uint8_t a) {
    // do not cast to `int8_t`, as there underflow is undefined behavior
    return -a;
}
INL uint8_t small_int8_shift_left(uint8_t a1, uint8_t a2) {
    int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

    // do not cast to `int8_t`, as there negative `a1` is undefined behavior
    return a1 << (uint8_t)rhs;
}
INL uint8_t small_int8_shift_right(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (((int8_t)a2 % 8) + 8) % 8; // this is smod 8

    return (uint8_t)(lhs >> rhs);
}
INL uint8_t small_int8_sub(uint8_t a1, uint8_t a2) {
    // do not cast to `int8_t`, as there overflow is undefined behavior
    return a1 - a2;
}
INL double small_int8_to_float(uint8_t a) { return (double)(int8_t) a; }
INL float small_int8_to_float32(uint8_t a) { return (float)(int8_t) a; }
INL size_t small_int8_to_isize(uint8_t a) { return (size_t)(ptrdiff_t)(int8_t)a; }
INL uint16_t small_int8_to_int16(uint8_t a) { return (uint16_t)(int16_t)(int8_t)a; }
INL uint32_t small_int8_to_int32(uint8_t a) { return (uint32_t)(int32_t)(int8_t)a; }
INL uint64_t small_int8_to_int64(uint8_t a) { return (uint64_t)(int64_t)(int8_t)a; }
INL uint8_t small_int8_xor(uint8_t a1, uint8_t a2) {
    int8_t lhs = (int8_t)a1;
    int8_t rhs = (int8_t)a2;

    return (uint8_t)(lhs ^ rhs);
}
INL uint16_t small_uint16_add(uint16_t a1, uint16_t a2) { return a1+a2; }
INL uint16_t small_uint16_complement(uint16_t a) { return ~a; }
INL uint8_t small_uint16_dec_le(uint16_t a1, uint16_t a2) { return a1 <= a2; }
INL uint8_t small_uint16_dec_lt(uint16_t a1, uint16_t a2) { return a1 < a2; }
INL uint16_t small_uint16_div(uint16_t a1, uint16_t a2) { return a2 == 0 ? 0  : a1/a2; }
INL uint16_t small_uint16_land(uint16_t a, uint16_t b) { return a & b; }
INL uint16_t small_uint16_log2(uint16_t a) {
    uint16_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
INL uint16_t small_uint16_lor(uint16_t a, uint16_t b) { return a | b; }
INL uint16_t small_uint16_mod(uint16_t a1, uint16_t a2) { return a2 == 0 ? a1 : a1%a2; }
INL uint16_t small_uint16_mul(uint16_t a1, uint16_t a2) { return 1U*a1*a2; }
INL uint16_t small_uint16_neg(uint16_t a) { return -a; }
INL uint16_t small_uint16_shift_left(uint16_t a, uint16_t b) { return a << (b % 16); }
INL uint16_t small_uint16_shift_right(uint16_t a, uint16_t b) { return a >> (b % 16); }
INL uint16_t small_uint16_sub(uint16_t a1, uint16_t a2) { return a1-a2; }
INL double small_uint16_to_float(uint16_t a) { return (double) a; }
INL float small_uint16_to_float32(uint16_t a) { return (float) a; }
INL uint32_t small_uint16_to_uint32(uint16_t a) { return ((uint32_t)a); }
INL uint64_t small_uint16_to_uint64(uint16_t a) { return ((uint64_t)a); }
INL uint8_t small_uint16_to_uint8(uint16_t a) { return ((uint8_t)a); }
INL size_t small_uint16_to_usize(uint16_t a) { return ((size_t)a); }
INL uint16_t small_uint16_xor(uint16_t a, uint16_t b) { return a ^ b; }
INL uint32_t small_uint32_div(uint32_t a1, uint32_t a2) { return a2 == 0 ? 0  : a1/a2; }
INL uint32_t small_uint32_log2(uint32_t a) {
    uint32_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
INL uint32_t small_uint32_neg(uint32_t a) { return -a; }
INL double small_uint32_to_float(uint32_t a) { return (double) a; }
INL float small_uint32_to_float32(uint32_t a) { return (float) a; }
INL size_t small_uint32_to_usize(uint32_t a) { return ((size_t)a); }
INL uint64_t small_uint64_complement(uint64_t a) { return ~a; }
INL uint64_t small_uint64_div(uint64_t a1, uint64_t a2) { return a2 == 0 ? 0  : a1/a2; }
INL uint64_t small_uint64_log2(uint64_t a) {
    uint64_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
INL uint64_t small_uint64_mod(uint64_t a1, uint64_t a2) { return a2 == 0 ? a1 : a1%a2; }
INL uint64_t small_uint64_add_mod(uint64_t a, uint64_t b, uint64_t modulus) {
    return a >= modulus - b ? a - (modulus - b) : a + b;
}
INL uint64_t small_uint64_mul_mod(uint64_t a, uint64_t b, uint64_t modulus) {
    if (modulus == 0) return a * b;
    if (modulus == 1) return 0;
#if defined(__SIZEOF_INT128__)
    __uint128_t product = (__uint128_t)a * (__uint128_t)b;
    if (product <= UINT64_MAX) return (uint64_t)product % modulus;
    return (uint64_t)(product % modulus);
#else
    /* Double and add keeps every intermediate below modulus without requiring 128-bit words. */
    a %= modulus;
    uint64_t result = 0;
    while (b != 0) {
        if (b & 1) result = small_uint64_add_mod(result, a, modulus);
        b >>= 1;
        if (b != 0) a = small_uint64_add_mod(a, a, modulus);
    }
    return result;
#endif
}
INL uint64_t small_uint64_neg(uint64_t a) { return -a; }
INL double small_uint64_to_float(uint64_t a) { return (double) a; }
INL float small_uint64_to_float32(uint64_t a) { return (float) a; }
INL uint16_t small_uint64_to_uint16(uint64_t a) { return ((uint16_t)a); }
INL uint8_t small_uint8_complement(uint8_t a) { return ~a; }
INL uint8_t small_uint8_div(uint8_t a1, uint8_t a2) { return a2 == 0 ? 0  : a1/a2; }
INL uint8_t small_uint8_log2(uint8_t a) {
    uint8_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
INL uint8_t small_uint8_mul(uint8_t a1, uint8_t a2) { return 1U*a1*a2; }
INL uint8_t small_uint8_neg(uint8_t a) { return -a; }
INL double small_uint8_to_float(uint8_t a) { return (double) a; }
INL float small_uint8_to_float32(uint8_t a) { return (float) a; }
INL uint16_t small_uint8_to_uint16(uint8_t a) { return ((uint16_t)a); }
INL uint64_t small_uint8_to_uint64(uint8_t a) { return ((uint64_t)a); }
INL size_t small_uint8_to_usize(uint8_t a) { return ((size_t)a); }
INL size_t small_usize_complement(size_t a) { return ~a; }
INL uint8_t small_usize_dec_le(size_t a1, size_t a2) { return a1 <= a2; }
INL size_t small_usize_div(size_t a1, size_t a2) { return a2 == 0 ? 0  : a1/a2; }
INL size_t small_usize_log2(size_t a) {
    size_t res = 0;
    while (a >= 2) {
        res++;
        a /= 2;
    }
    return res;
}
INL size_t small_usize_lor(size_t a, size_t b) { return a | b; }
INL size_t small_usize_mod(size_t a1, size_t a2) { return a2 == 0 ? a1 : a1%a2; }
INL size_t small_usize_mul(size_t a1, size_t a2) { return a1*a2; }
INL size_t small_usize_neg(size_t a) { return -a; }
INL size_t small_usize_shift_left(size_t a, size_t b) { return a << (b %  (sizeof(size_t) * 8)); }
INL double small_usize_to_float(size_t a) { return (double) a; }
INL float small_usize_to_float32(size_t a) { return (float) a; }
INL uint16_t small_usize_to_uint16(size_t a) { return ((uint16_t)a); }
INL uint32_t small_usize_to_uint32(size_t a) { return ((uint32_t)a); }
INL uint64_t small_usize_to_uint64(size_t a) { return ((uint64_t)a); }
INL uint8_t small_usize_to_uint8(size_t a) { return ((uint8_t)a); }
INL size_t small_usize_xor(size_t a, size_t b) { return a ^ b; }
INL size_t p_Bool_toISize(uint8_t a) { return small_bool_to_isize(a); }
INL uint16_t p_Bool_toInt16(uint8_t a) { return small_bool_to_int16(a); }
INL uint32_t p_Bool_toInt32(uint8_t a) { return small_bool_to_int32(a); }
INL uint64_t p_Bool_toInt64(uint8_t a) { return small_bool_to_int64(a); }
INL uint8_t p_Bool_toInt8(uint8_t a) { return small_bool_to_int8(a); }
INL uint16_t p_Bool_toUInt16(uint8_t a) { return small_bool_to_uint16(a); }
INL uint32_t p_Bool_toUInt32(uint8_t a) { return small_bool_to_uint32(a); }
INL uint64_t p_Bool_toUInt64(uint8_t a) { return small_bool_to_uint64(a); }
INL uint8_t p_Bool_toUInt8(uint8_t a) { return small_bool_to_uint8(a); }
INL size_t p_Bool_toUSize(uint8_t a) { return small_bool_to_usize(a); }
INL float p_Float32_abs(float a) { return fabsf(a); }
INL float p_Float32_acos(float a) { return acosf(a); }
INL float p_Float32_acosh(float a) { return acoshf(a); }
INL float p_Float32_add(float a, float b) { return small_float32_add(a, b); }
INL float p_Float32_asin(float a) { return asinf(a); }
INL float p_Float32_asinh(float a) { return asinhf(a); }
INL float p_Float32_atan(float a) { return atanf(a); }
INL float p_Float32_atan2(float a, float b) { return atan2f(a, b); }
INL float p_Float32_atanh(float a) { return atanhf(a); }
INL uint8_t p_Float32_beq(float a, float b) { return small_float32_beq(a, b); }
INL float p_Float32_cbrt(float a) { return cbrtf(a); }
INL float p_Float32_ceil(float a) { return ceilf(a); }
INL float p_Float32_cos(float a) { return cosf(a); }
INL float p_Float32_cosh(float a) { return coshf(a); }
INL uint8_t p_Float32_decLe(float a, float b) { return small_float32_decLe(a, b); }
INL uint8_t p_Float32_decLt(float a, float b) { return small_float32_decLt(a, b); }
INL float p_Float32_div(float a, float b) { return small_float32_div(a, b); }
INL float p_Float32_exp(float a) { return expf(a); }
INL float p_Float32_exp2(float a) { return exp2f(a); }
INL float p_Float32_floor(float a) { return floorf(a); }
INL float p_Float32_fma(float a, float b, float c) { return fmaf(a, b, c); }
INL uint8_t p_Float32_isFinite(float a) { return small_float32_isfinite(a); }
INL uint8_t p_Float32_isInf(float a) { return small_float32_isinf(a); }
INL uint8_t p_Float32_isNaN(float a) { return small_float32_isnan(a); }
INL uint8_t p_Float32_le(float a, float b) { return small_float32_decLe(a, b); }
INL float p_Float32_log(float a) { return logf(a); }
INL float p_Float32_log10(float a) { return log10f(a); }
INL float p_Float32_log2(float a) { return log2f(a); }
INL uint8_t p_Float32_lt(float a, float b) { return small_float32_decLt(a, b); }
INL float p_Float32_maximum(float a, float b) { return small_float32_maximum(a, b); }
INL float p_Float32_maximumNumber(float a, float b) { return small_float32_maximum_number(a, b); }
INL float p_Float32_minimum(float a, float b) { return small_float32_minimum(a, b); }
INL float p_Float32_minimumNumber(float a, float b) { return small_float32_minimum_number(a, b); }
INL float p_Float32_mul(float a, float b) { return small_float32_mul(a, b); }
INL float p_Float32_neg(float a) { return small_float32_negate(a); }
INL float p_Float32_ofBits(uint32_t a) { return small_float32_of_bits(a); }
INL float p_Float32_ofModel(uint32_t a) { return small_float32_of_bits(a); }
INL float p_Float32_pow(float a, float b) { return powf(a, b); }
INL float p_Float32_round(float a) { return roundf(a); }
INL float p_Float32_sin(float a) { return sinf(a); }
INL float p_Float32_sinh(float a) { return sinhf(a); }
INL float p_Float32_sqrt(float a) { return sqrtf(a); }
INL float p_Float32_sub(float a, float b) { return small_float32_sub(a, b); }
INL float p_Float32_tan(float a) { return tanf(a); }
INL float p_Float32_tanh(float a) { return tanhf(a); }
INL uint32_t p_Float32_toBits(float a) { return small_float32_to_bits(a); }
INL double p_Float32_toFloat(float a) { return small_float32_to_float(a); }
INL size_t p_Float32_toISize(float a) { return small_float32_to_isize(a); }
INL uint16_t p_Float32_toInt16(float a) { return small_float32_to_int16(a); }
INL uint32_t p_Float32_toInt32(float a) { return small_float32_to_int32(a); }
INL uint64_t p_Float32_toInt64(float a) { return small_float32_to_int64(a); }
INL uint8_t p_Float32_toInt8(float a) { return small_float32_to_int8(a); }
INL uint32_t p_Float32_toModel(float a) { return small_float32_to_bits(a); }
INL uint16_t p_Float32_toUInt16(float a) { return small_float32_to_uint16(a); }
INL uint32_t p_Float32_toUInt32(float a) { return small_float32_to_uint32(a); }
INL uint64_t p_Float32_toUInt64(float a) { return small_float32_to_uint64(a); }
INL uint8_t p_Float32_toUInt8(float a) { return small_float32_to_uint8(a); }
INL size_t p_Float32_toUSize(float a) { return small_float32_to_usize(a); }
INL double p_Float_abs(double a) { return fabs(a); }
INL double p_Float_acos(double a) { return acos(a); }
INL double p_Float_acosh(double a) { return acosh(a); }
INL double p_Float_add(double a, double b) { return small_float_add(a, b); }
INL double p_Float_asin(double a) { return asin(a); }
INL double p_Float_asinh(double a) { return asinh(a); }
INL double p_Float_atan(double a) { return atan(a); }
INL double p_Float_atan2(double a, double b) { return atan2(a, b); }
INL double p_Float_atanh(double a) { return atanh(a); }
INL uint8_t p_Float_beq(double a, double b) { return small_float_beq(a, b); }
INL double p_Float_cbrt(double a) { return cbrt(a); }
INL double p_Float_ceil(double a) { return ceil(a); }
INL double p_Float_cos(double a) { return cos(a); }
INL double p_Float_cosh(double a) { return cosh(a); }
INL uint8_t p_Float_decLe(double a, double b) { return small_float_decLe(a, b); }
INL uint8_t p_Float_decLt(double a, double b) { return small_float_decLt(a, b); }
INL double p_Float_div(double a, double b) { return small_float_div(a, b); }
INL double p_Float_exp(double a) { return exp(a); }
INL double p_Float_exp2(double a) { return exp2(a); }
INL double p_Float_floor(double a) { return floor(a); }
INL double p_Float_fma(double a, double b, double c) { return fma(a, b, c); }
INL uint8_t p_Float_isFinite(double a) { return small_float_isfinite(a); }
INL uint8_t p_Float_isInf(double a) { return small_float_isinf(a); }
INL uint8_t p_Float_isNaN(double a) { return small_float_isnan(a); }
INL uint8_t p_Float_le(double a, double b) { return small_float_decLe(a, b); }
INL double p_Float_log(double a) { return log(a); }
INL double p_Float_log10(double a) { return log10(a); }
INL double p_Float_log2(double a) { return log2(a); }
INL uint8_t p_Float_lt(double a, double b) { return small_float_decLt(a, b); }
INL double p_Float_maximum(double a, double b) { return small_float_maximum(a, b); }
INL double p_Float_maximumNumber(double a, double b) { return small_float_maximum_number(a, b); }
INL double p_Float_minimum(double a, double b) { return small_float_minimum(a, b); }
INL double p_Float_minimumNumber(double a, double b) { return small_float_minimum_number(a, b); }
INL double p_Float_mul(double a, double b) { return small_float_mul(a, b); }
INL double p_Float_neg(double a) { return small_float_negate(a); }
INL double p_Float_ofBits(uint64_t a) { return small_float_of_bits(a); }
INL double p_Float_ofModel(uint64_t a) { return small_float_of_bits(a); }
INL double p_Float_pow(double a, double b) { return pow(a, b); }
INL double p_Float_round(double a) { return round(a); }
INL double p_Float_sin(double a) { return sin(a); }
INL double p_Float_sinh(double a) { return sinh(a); }
INL double p_Float_sqrt(double a) { return sqrt(a); }
INL double p_Float_sub(double a, double b) { return small_float_sub(a, b); }
INL double p_Float_tan(double a) { return tan(a); }
INL double p_Float_tanh(double a) { return tanh(a); }
INL uint64_t p_Float_toBits(double a) { return small_float_to_bits(a); }
INL float p_Float_toFloat32(double a) { return small_float_to_float32(a); }
INL size_t p_Float_toISize(double a) { return small_float_to_isize(a); }
INL uint16_t p_Float_toInt16(double a) { return small_float_to_int16(a); }
INL uint32_t p_Float_toInt32(double a) { return small_float_to_int32(a); }
INL uint64_t p_Float_toInt64(double a) { return small_float_to_int64(a); }
INL uint8_t p_Float_toInt8(double a) { return small_float_to_int8(a); }
INL uint64_t p_Float_toModel(double a) { return small_float_to_bits(a); }
INL uint16_t p_Float_toUInt16(double a) { return small_float_to_uint16(a); }
INL uint32_t p_Float_toUInt32(double a) { return small_float_to_uint32(a); }
INL uint64_t p_Float_toUInt64(double a) { return small_float_to_uint64(a); }
INL uint8_t p_Float_toUInt8(double a) { return small_float_to_uint8(a); }
INL size_t p_Float_toUSize(double a) { return small_float_to_usize(a); }
INL size_t p_ISize_abs(size_t a) { return small_isize_abs(a); }
INL size_t p_ISize_add(size_t a, size_t b) { return small_isize_add(a, b); }
INL size_t p_ISize_complement(size_t a) { return small_isize_complement(a); }
INL uint8_t p_ISize_decEq(size_t a, size_t b) { return small_isize_dec_eq(a, b); }
INL uint8_t p_ISize_decLe(size_t a, size_t b) { return small_isize_dec_le(a, b); }
INL uint8_t p_ISize_decLt(size_t a, size_t b) { return small_isize_dec_lt(a, b); }
INL size_t p_ISize_div(size_t a, size_t b) { return small_isize_div(a, b); }
INL size_t p_ISize_land(size_t a, size_t b) { return small_isize_land(a, b); }
INL size_t p_ISize_lor(size_t a, size_t b) { return small_isize_lor(a, b); }
INL size_t p_ISize_mod(size_t a, size_t b) { return small_isize_mod(a, b); }
INL size_t p_ISize_mul(size_t a, size_t b) { return small_isize_mul(a, b); }
INL size_t p_ISize_neg(size_t a) { return small_isize_neg(a); }
INL size_t p_ISize_shiftLeft(size_t a, size_t b) { return small_isize_shift_left(a, b); }
INL size_t p_ISize_shiftRight(size_t a, size_t b) { return small_isize_shift_right(a, b); }
INL size_t p_ISize_sub(size_t a, size_t b) { return small_isize_sub(a, b); }
INL double p_ISize_toFloat(size_t a) { return small_isize_to_float(a); }
INL float p_ISize_toFloat32(size_t a) { return small_isize_to_float32(a); }
INL uint16_t p_ISize_toInt16(size_t a) { return small_isize_to_int16(a); }
INL uint32_t p_ISize_toInt32(size_t a) { return small_isize_to_int32(a); }
INL uint64_t p_ISize_toInt64(size_t a) { return small_isize_to_int64(a); }
INL uint8_t p_ISize_toInt8(size_t a) { return small_isize_to_int8(a); }
INL size_t p_ISize_xor(size_t a, size_t b) { return small_isize_xor(a, b); }
INL uint16_t p_Int16_abs(uint16_t a) { return small_int16_abs(a); }
INL uint16_t p_Int16_add(uint16_t a, uint16_t b) { return small_int16_add(a, b); }
INL uint16_t p_Int16_complement(uint16_t a) { return small_int16_complement(a); }
INL uint8_t p_Int16_decEq(uint16_t a, uint16_t b) { return small_int16_dec_eq(a, b); }
INL uint8_t p_Int16_decLe(uint16_t a, uint16_t b) { return small_int16_dec_le(a, b); }
INL uint8_t p_Int16_decLt(uint16_t a, uint16_t b) { return small_int16_dec_lt(a, b); }
INL uint16_t p_Int16_div(uint16_t a, uint16_t b) { return small_int16_div(a, b); }
INL uint16_t p_Int16_land(uint16_t a, uint16_t b) { return small_int16_land(a, b); }
INL uint16_t p_Int16_lor(uint16_t a, uint16_t b) { return small_int16_lor(a, b); }
INL uint16_t p_Int16_mod(uint16_t a, uint16_t b) { return small_int16_mod(a, b); }
INL uint16_t p_Int16_mul(uint16_t a, uint16_t b) { return small_int16_mul(a, b); }
INL uint16_t p_Int16_neg(uint16_t a) { return small_int16_neg(a); }
INL uint16_t p_Int16_shiftLeft(uint16_t a, uint16_t b) { return small_int16_shift_left(a, b); }
INL uint16_t p_Int16_shiftRight(uint16_t a, uint16_t b) { return small_int16_shift_right(a, b); }
INL uint16_t p_Int16_sub(uint16_t a, uint16_t b) { return small_int16_sub(a, b); }
INL double p_Int16_toFloat(uint16_t a) { return small_int16_to_float(a); }
INL float p_Int16_toFloat32(uint16_t a) { return small_int16_to_float32(a); }
INL size_t p_Int16_toISize(uint16_t a) { return small_int16_to_isize(a); }
INL uint32_t p_Int16_toInt32(uint16_t a) { return small_int16_to_int32(a); }
INL uint64_t p_Int16_toInt64(uint16_t a) { return small_int16_to_int64(a); }
INL uint8_t p_Int16_toInt8(uint16_t a) { return small_int16_to_int8(a); }
INL uint16_t p_Int16_xor(uint16_t a, uint16_t b) { return small_int16_xor(a, b); }
INL uint32_t p_Int32_abs(uint32_t a) { return small_int32_abs(a); }
INL uint32_t p_Int32_add(uint32_t a, uint32_t b) { return small_int32_add(a, b); }
INL uint32_t p_Int32_complement(uint32_t a) { return small_int32_complement(a); }
INL uint8_t p_Int32_decEq(uint32_t a, uint32_t b) { return small_int32_dec_eq(a, b); }
INL uint8_t p_Int32_decLe(uint32_t a, uint32_t b) { return small_int32_dec_le(a, b); }
INL uint8_t p_Int32_decLt(uint32_t a, uint32_t b) { return small_int32_dec_lt(a, b); }
INL uint32_t p_Int32_div(uint32_t a, uint32_t b) { return small_int32_div(a, b); }
INL uint32_t p_Int32_land(uint32_t a, uint32_t b) { return small_int32_land(a, b); }
INL uint32_t p_Int32_lor(uint32_t a, uint32_t b) { return small_int32_lor(a, b); }
INL uint32_t p_Int32_mod(uint32_t a, uint32_t b) { return small_int32_mod(a, b); }
INL uint32_t p_Int32_mul(uint32_t a, uint32_t b) { return small_int32_mul(a, b); }
INL uint32_t p_Int32_neg(uint32_t a) { return small_int32_neg(a); }
INL uint32_t p_Int32_shiftLeft(uint32_t a, uint32_t b) { return small_int32_shift_left(a, b); }
INL uint32_t p_Int32_shiftRight(uint32_t a, uint32_t b) { return small_int32_shift_right(a, b); }
INL uint32_t p_Int32_sub(uint32_t a, uint32_t b) { return small_int32_sub(a, b); }
INL double p_Int32_toFloat(uint32_t a) { return small_int32_to_float(a); }
INL float p_Int32_toFloat32(uint32_t a) { return small_int32_to_float32(a); }
INL size_t p_Int32_toISize(uint32_t a) { return small_int32_to_isize(a); }
INL uint16_t p_Int32_toInt16(uint32_t a) { return small_int32_to_int16(a); }
INL uint64_t p_Int32_toInt64(uint32_t a) { return small_int32_to_int64(a); }
INL uint8_t p_Int32_toInt8(uint32_t a) { return small_int32_to_int8(a); }
INL uint32_t p_Int32_xor(uint32_t a, uint32_t b) { return small_int32_xor(a, b); }
INL uint64_t p_Int64_abs(uint64_t a) { return small_int64_abs(a); }
INL uint64_t p_Int64_add(uint64_t a, uint64_t b) { return small_int64_add(a, b); }
INL uint64_t p_Int64_complement(uint64_t a) { return small_int64_complement(a); }
INL uint8_t p_Int64_decEq(uint64_t a, uint64_t b) { return small_int64_dec_eq(a, b); }
INL uint8_t p_Int64_decLe(uint64_t a, uint64_t b) { return small_int64_dec_le(a, b); }
INL uint8_t p_Int64_decLt(uint64_t a, uint64_t b) { return small_int64_dec_lt(a, b); }
INL uint64_t p_Int64_div(uint64_t a, uint64_t b) { return small_int64_div(a, b); }
INL uint64_t p_Int64_land(uint64_t a, uint64_t b) { return small_int64_land(a, b); }
INL uint64_t p_Int64_lor(uint64_t a, uint64_t b) { return small_int64_lor(a, b); }
INL uint64_t p_Int64_mod(uint64_t a, uint64_t b) { return small_int64_mod(a, b); }
INL uint64_t p_Int64_mul(uint64_t a, uint64_t b) { return small_int64_mul(a, b); }
INL uint64_t p_Int64_neg(uint64_t a) { return small_int64_neg(a); }
INL uint64_t p_Int64_shiftLeft(uint64_t a, uint64_t b) { return small_int64_shift_left(a, b); }
INL uint64_t p_Int64_shiftRight(uint64_t a, uint64_t b) { return small_int64_shift_right(a, b); }
INL uint64_t p_Int64_sub(uint64_t a, uint64_t b) { return small_int64_sub(a, b); }
INL double p_Int64_toFloat(uint64_t a) { return small_int64_to_float(a); }
INL float p_Int64_toFloat32(uint64_t a) { return small_int64_to_float32(a); }
INL size_t p_Int64_toISize(uint64_t a) { return small_int64_to_isize(a); }
INL uint16_t p_Int64_toInt16(uint64_t a) { return small_int64_to_int16(a); }
INL uint32_t p_Int64_toInt32(uint64_t a) { return small_int64_to_int32(a); }
INL uint8_t p_Int64_toInt8(uint64_t a) { return small_int64_to_int8(a); }
INL uint64_t p_Int64_xor(uint64_t a, uint64_t b) { return small_int64_xor(a, b); }
INL uint8_t p_Int8_abs(uint8_t a) { return small_int8_abs(a); }
INL uint8_t p_Int8_add(uint8_t a, uint8_t b) { return small_int8_add(a, b); }
INL uint8_t p_Int8_complement(uint8_t a) { return small_int8_complement(a); }
INL uint8_t p_Int8_decEq(uint8_t a, uint8_t b) { return small_int8_dec_eq(a, b); }
INL uint8_t p_Int8_decLe(uint8_t a, uint8_t b) { return small_int8_dec_le(a, b); }
INL uint8_t p_Int8_decLt(uint8_t a, uint8_t b) { return small_int8_dec_lt(a, b); }
INL uint8_t p_Int8_div(uint8_t a, uint8_t b) { return small_int8_div(a, b); }
INL uint8_t p_Int8_land(uint8_t a, uint8_t b) { return small_int8_land(a, b); }
INL uint8_t p_Int8_lor(uint8_t a, uint8_t b) { return small_int8_lor(a, b); }
INL uint8_t p_Int8_mod(uint8_t a, uint8_t b) { return small_int8_mod(a, b); }
INL uint8_t p_Int8_mul(uint8_t a, uint8_t b) { return small_int8_mul(a, b); }
INL uint8_t p_Int8_neg(uint8_t a) { return small_int8_neg(a); }
INL uint8_t p_Int8_shiftLeft(uint8_t a, uint8_t b) { return small_int8_shift_left(a, b); }
INL uint8_t p_Int8_shiftRight(uint8_t a, uint8_t b) { return small_int8_shift_right(a, b); }
INL uint8_t p_Int8_sub(uint8_t a, uint8_t b) { return small_int8_sub(a, b); }
INL double p_Int8_toFloat(uint8_t a) { return small_int8_to_float(a); }
INL float p_Int8_toFloat32(uint8_t a) { return small_int8_to_float32(a); }
INL size_t p_Int8_toISize(uint8_t a) { return small_int8_to_isize(a); }
INL uint16_t p_Int8_toInt16(uint8_t a) { return small_int8_to_int16(a); }
INL uint32_t p_Int8_toInt32(uint8_t a) { return small_int8_to_int32(a); }
INL uint64_t p_Int8_toInt64(uint8_t a) { return small_int8_to_int64(a); }
INL uint8_t p_Int8_xor(uint8_t a, uint8_t b) { return small_int8_xor(a, b); }
INL uint16_t p_UInt16_add(uint16_t a, uint16_t b) { return small_uint16_add(a, b); }
INL uint16_t p_UInt16_complement(uint16_t a) { return small_uint16_complement(a); }
INL uint8_t p_UInt16_decLe(uint16_t a, uint16_t b) { return small_uint16_dec_le(a, b); }
INL uint8_t p_UInt16_decLt(uint16_t a, uint16_t b) { return small_uint16_dec_lt(a, b); }
INL uint16_t p_UInt16_div(uint16_t a, uint16_t b) { return small_uint16_div(a, b); }
INL uint16_t p_UInt16_land(uint16_t a, uint16_t b) { return small_uint16_land(a, b); }
INL uint16_t p_UInt16_log2(uint16_t a) { return small_uint16_log2(a); }
INL uint16_t p_UInt16_lor(uint16_t a, uint16_t b) { return small_uint16_lor(a, b); }
INL uint16_t p_UInt16_mod(uint16_t a, uint16_t b) { return small_uint16_mod(a, b); }
INL uint16_t p_UInt16_mul(uint16_t a, uint16_t b) { return small_uint16_mul(a, b); }
INL uint16_t p_UInt16_neg(uint16_t a) { return small_uint16_neg(a); }
INL uint16_t p_UInt16_shiftLeft(uint16_t a, uint16_t b) { return small_uint16_shift_left(a, b); }
INL uint16_t p_UInt16_shiftRight(uint16_t a, uint16_t b) { return small_uint16_shift_right(a, b); }
INL uint16_t p_UInt16_sub(uint16_t a, uint16_t b) { return small_uint16_sub(a, b); }
INL double p_UInt16_toFloat(uint16_t a) { return small_uint16_to_float(a); }
INL float p_UInt16_toFloat32(uint16_t a) { return small_uint16_to_float32(a); }
INL uint32_t p_UInt16_toUInt32(uint16_t a) { return small_uint16_to_uint32(a); }
INL uint64_t p_UInt16_toUInt64(uint16_t a) { return small_uint16_to_uint64(a); }
INL uint8_t p_UInt16_toUInt8(uint16_t a) { return small_uint16_to_uint8(a); }
INL size_t p_UInt16_toUSize(uint16_t a) { return small_uint16_to_usize(a); }
INL uint16_t p_UInt16_xor(uint16_t a, uint16_t b) { return small_uint16_xor(a, b); }
INL uint32_t p_UInt32_div(uint32_t a, uint32_t b) { return small_uint32_div(a, b); }
INL uint32_t p_UInt32_log2(uint32_t a) { return small_uint32_log2(a); }
INL uint32_t p_UInt32_neg(uint32_t a) { return small_uint32_neg(a); }
INL double p_UInt32_toFloat(uint32_t a) { return small_uint32_to_float(a); }
INL float p_UInt32_toFloat32(uint32_t a) { return small_uint32_to_float32(a); }
INL size_t p_UInt32_toUSize(uint32_t a) { return small_uint32_to_usize(a); }
INL uint64_t p_UInt64_complement(uint64_t a) { return small_uint64_complement(a); }
INL uint64_t p_UInt64_div(uint64_t a, uint64_t b) { return small_uint64_div(a, b); }
INL uint64_t p_UInt64_log2(uint64_t a) { return small_uint64_log2(a); }
INL uint64_t p_UInt64_mod(uint64_t a, uint64_t b) { return small_uint64_mod(a, b); }
INL uint64_t p_UInt64_mulMod(uint64_t a, uint64_t b, uint64_t c) { return small_uint64_mul_mod(a, b, c); }
INL uint64_t p_UInt64_neg(uint64_t a) { return small_uint64_neg(a); }
INL double p_UInt64_toFloat(uint64_t a) { return small_uint64_to_float(a); }
INL float p_UInt64_toFloat32(uint64_t a) { return small_uint64_to_float32(a); }
INL uint16_t p_UInt64_toUInt16(uint64_t a) { return small_uint64_to_uint16(a); }
INL uint8_t p_UInt8_complement(uint8_t a) { return small_uint8_complement(a); }
INL uint8_t p_UInt8_div(uint8_t a, uint8_t b) { return small_uint8_div(a, b); }
INL uint8_t p_UInt8_log2(uint8_t a) { return small_uint8_log2(a); }
INL uint8_t p_UInt8_mul(uint8_t a, uint8_t b) { return small_uint8_mul(a, b); }
INL uint8_t p_UInt8_neg(uint8_t a) { return small_uint8_neg(a); }
INL double p_UInt8_toFloat(uint8_t a) { return small_uint8_to_float(a); }
INL float p_UInt8_toFloat32(uint8_t a) { return small_uint8_to_float32(a); }
INL uint16_t p_UInt8_toUInt16(uint8_t a) { return small_uint8_to_uint16(a); }
INL uint64_t p_UInt8_toUInt64(uint8_t a) { return small_uint8_to_uint64(a); }
INL size_t p_UInt8_toUSize(uint8_t a) { return small_uint8_to_usize(a); }
INL size_t p_USize_complement(size_t a) { return small_usize_complement(a); }
INL uint8_t p_USize_decLe(size_t a, size_t b) { return small_usize_dec_le(a, b); }
INL size_t p_USize_div(size_t a, size_t b) { return small_usize_div(a, b); }
INL size_t p_USize_log2(size_t a) { return small_usize_log2(a); }
INL size_t p_USize_lor(size_t a, size_t b) { return small_usize_lor(a, b); }
INL size_t p_USize_mod(size_t a, size_t b) { return small_usize_mod(a, b); }
INL size_t p_USize_mul(size_t a, size_t b) { return small_usize_mul(a, b); }
INL size_t p_USize_neg(size_t a) { return small_usize_neg(a); }
INL size_t p_USize_shiftLeft(size_t a, size_t b) { return small_usize_shift_left(a, b); }
INL double p_USize_toFloat(size_t a) { return small_usize_to_float(a); }
INL float p_USize_toFloat32(size_t a) { return small_usize_to_float32(a); }
INL uint16_t p_USize_toUInt16(size_t a) { return small_usize_to_uint16(a); }
INL uint32_t p_USize_toUInt32(size_t a) { return small_usize_to_uint32(a); }
INL uint64_t p_USize_toUInt64(size_t a) { return small_usize_to_uint64(a); }
INL uint8_t p_USize_toUInt8(size_t a) { return small_usize_to_uint8(a); }
INL size_t p_USize_xor(size_t a, size_t b) { return small_usize_xor(a, b); }
