// Independent check for the single terminal 111384. No primitive-tuple table is used.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using u64 = std::uint64_t;
using wide = __uint128_t;

int main() {
    constexpr u64 t = 111384;
    constexpr int mod = 4 * 3 * 5 * 11 * 13;
    std::vector<bool> possible(mod);
    for (int i = 0; i < mod; ++i)
        possible[(i * i) % mod] = true;
    unsigned long long examined = 0;
    int diagonal = 0, strict = 0;
    for (u64 p = 1; p < t; ++p) {
        // If neither p nor q carries a full block 8, 9, or 7, the square D below
        // has unit part -1 times a square modulo 4, 3, or 7, respectively.
        u64 stride = 1;
        for (u64 b : {8, 9, 7})
            if (p % b != 0)
                stride *= b;
        const u64 p2 = p * p, t2 = t * t;
        for (u64 q = ((p + stride - 1) / stride) * stride; q < t; q += stride) {
            ++examined;
            const wide d = wide(t2) * p2 + wide(t2 - p2) * q * q;
            if (!possible[static_cast<unsigned>(d % mod)])
                continue;
            u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(d)));
            while (wide(r + 1) * (r + 1) <= d)
                ++r;
            while (wide(r) * r > d)
                --r;
            if (wide(r) * r != d || t * p * q % r != 0)
                continue;
            if (p == q)
                ++diagonal;
            else
                ++strict;
            std::cout << t * p * q / r << ',' << p << ',' << q << '\n';
        }
    }
    std::cerr << examined << " candidate pairs; " << strict << " strict, " << diagonal
              << " diagonal.\n";
    return !(strict == 39 && diagonal == 1);
}
