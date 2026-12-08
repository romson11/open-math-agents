// Exact finite verification for OEIS A355814. Build: c++ -O3 -std=c++17 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;
using Triple = std::array<int, 3>; // s, p, q with s < p <= q < t
struct Block {
    int prime, power;
};

std::vector<Block> blocks(int n) {
    std::vector<Block> result;
    for (int p = 2; p <= n / p; ++p) {
        if (n % p != 0)
            continue;
        int power = 1;
        do {
            power *= p;
            n /= p;
        } while (n % p == 0);
        result.push_back({p, power});
    }
    if (n > 1)
        result.push_back({n, n});
    std::sort(result.begin(), result.end(), [](Block a, Block b) { return a.power > b.power; });
    return result;
}

u128 square(u64 n) { return static_cast<u128>(n) * n; }

u64 exact_square_root(u128 n) {
    // Floating point seeds the search only. Both corrections and the final test are exact.
    u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (square(r + 1) <= n)
        ++r;
    while (square(r) > n)
        --r;
    return square(r) == n ? r : 0;
}

bool square_mod_64(u64 n) {
    constexpr u64 mask = (u64(1) << 0) | (u64(1) << 1) | (u64(1) << 4) | (u64(1) << 9) |
                         (u64(1) << 16) | (u64(1) << 17) | (u64(1) << 25) | (u64(1) << 33) |
                         (u64(1) << 36) | (u64(1) << 41) | (u64(1) << 49) | (u64(1) << 57);
    return ((mask >> (n & 63)) & 1) != 0;
}

class PrimitiveSearch {
    int t;
    std::vector<Block> block;
    std::vector<int> place;
    // A ternary digit 0 forbids the full block, 1 requires it, and 2 requires
    // it as a unique carrier and imposes the square congruence.
    std::array<std::vector<std::vector<int>>, 2> cache;
    std::array<std::vector<bool>, 2> built;
    std::set<Triple> solutions;

    const std::vector<int> &domain(int code, bool left) {
        int side = left ? 1 : 0;
        auto &entries = cache[side][code];
        if (built[side][code])
            return entries;
        built[side][code] = true;
        std::array<int, 10> digit{};
        int stride = 1;
        for (std::size_t i = 0; i < block.size(); ++i) {
            digit[i] = (code / place[i]) % 3;
            if (digit[i])
                stride *= block[i].power;
            if (left && digit[i] == 2 && (block[i].prime == 2 || block[i].prime % 4 == 3))
                return entries;
        }
        for (int x = stride; x < t; x += stride) {
            bool ok = true;
            for (std::size_t i = 0; i < block.size() && ok; ++i) {
                auto [p, b] = block[i];
                if (digit[i] == 0)
                    ok = x % b != 0;
                else if (digit[i] == 2) {
                    u64 u = x / b, v = t / b, mod = u64(p) * p;
                    ok = left ? (u * u + v * v) % mod == 0 : ((v * v - u * u) % mod == 0);
                }
            }
            if (ok)
                entries.push_back(x);
        }
        return entries;
    }

    // Any two smaller denominators determine the third. All accepted roots are exact.
    void recover(int i, int j, int x, int y) {
        if (i > j) {
            std::swap(i, j);
            std::swap(x, y);
        }
        if ((i == 0 && x >= y) || (i == 1 && x > y))
            return;
        u64 tx = u64(t) * x, ty = u64(t) * y, xy = u64(x) * y;
        u128 D = i == 0 ? (square(ty) - square(tx) + square(xy))
                        : (square(tx) + square(ty) - square(xy));
        if (!square_mod_64(static_cast<u64>(D)))
            return;
        u64 r = exact_square_root(D), product = u64(t) * xy;
        if (r == 0 || product % r)
            return;
        u64 z = product / r;
        if (z == 0 || z >= u64(t))
            return;
        Triple v{};
        v[i] = x;
        v[j] = y;
        v[3 - i - j] = static_cast<int>(z);
        if (v[0] >= v[1] || v[1] > v[2])
            return;
        if (std::gcd(std::gcd(t, v[0]), std::gcd(v[1], v[2])) != 1)
            return;
        solutions.insert(v);
    }

    void visit(std::size_t depth, std::array<int, 3> code) {
        if (depth == block.size()) {
            std::array<const std::vector<int> *, 3> values;
            for (int i = 0; i < 3; ++i) {
                values[i] = &domain(code[i], i == 0);
                if (values[i]->empty())
                    return;
            }
            int skip = 0;
            for (int i = 1; i < 3; ++i)
                if (values[i]->size() > values[skip]->size())
                    skip = i;
            int i = (skip + 1) % 3, j = (skip + 2) % 3;
            for (int x : *values[i])
                for (int y : *values[j])
                    recover(i, j, x, y);
            return;
        }
        // A full prime power divides exactly one or two of the three slots.
        int pos = place[depth];
        for (int distinguished = 0; distinguished < 3; ++distinguished) {
            auto single = code, twice = code;
            single[distinguished] += 2 * pos;
            for (int i = 0; i < 3; ++i)
                if (i != distinguished)
                    twice[i] += pos;
            visit(depth + 1, single);
            visit(depth + 1, twice);
        }
    }

  public:
    explicit PrimitiveSearch(int value) : t(value), block(blocks(t)) {
        int size = 1;
        for (std::size_t i = 0; i < block.size(); ++i) {
            place.push_back(size);
            size *= 3;
        }
        for (int side = 0; side < 2; ++side) {
            cache[side].resize(size);
            built[side].resize(size);
        }
    }
    std::set<Triple> run() {
        visit(0, {0, 0, 0});
        return std::move(solutions);
    }
};

int direct(int t) {
    int count = 0;
    for (int p = 1; p < t; ++p)
        for (int q = p; q < t; ++q) {
            u64 tp = u64(t) * p, tq = u64(t) * q, pq = u64(p) * q;
            u64 r = exact_square_root(square(tp) + square(tq) - square(pq));
            if (r && (u64(t) * pq) % r == 0)
                count += 1 + (p != q);
        }
    return count;
}

int main(int argc, char **argv) {
    constexpr int witness = 111384, count = 79, divisor = 35, test_limit = 300;
    std::string prefix = argc > 1 ? argv[1] : "a355814";
    if (argc > 3 || (argc == 3 && std::string(argv[2]) != "--all")) {
        std::cerr << "Usage: verify [output-prefix [--all]]\n";
        return 2;
    }
    bool all = argc == 3;
    std::vector<int> targets, primitive(witness + 1);
    for (int i = 1; i < witness; ++i)
        if (all || i % divisor == 0)
            targets.push_back(i);
    targets.push_back(witness);
    std::vector<bool> needed(witness + 1);
    for (int n : targets)
        for (int d = 1; d <= n / d; ++d)
            if (n % d == 0) {
                needed[d] = true;
                needed[n / d] = true;
            }
    for (int t = 1; t <= test_limit; ++t)
        needed[t] = true;
    std::ofstream triples(prefix + "-primitive.csv");
    triples.exceptions(std::ios::failbit | std::ios::badbit);
    triples << "t,s,p,q\n";
    int number_triples = 0;
    for (int t = 1; t <= witness; ++t)
        if (needed[t]) {
            for (auto v : PrimitiveSearch(t).run()) {
                primitive[t] += 1 + (v[1] != v[2]);
                ++number_triples;
                triples << t << ',' << v[0] << ',' << v[1] << ',' << v[2] << '\n';
            }
        }
    // Every original quadruple is a unique positive multiple of a primitive one.
    auto total = [&](int t) {
        int ans = 0;
        for (int d = 1; d <= t / d; ++d)
            if (t % d == 0) {
                ans += primitive[d];
                if (d != t / d)
                    ans += primitive[t / d];
            }
        return ans;
    };
    for (int t = 1; t <= test_limit; ++t)
        if (total(t) != direct(t))
            throw std::runtime_error("direct comparison failed at " + std::to_string(t));
    std::ofstream counts(prefix + "-counts.csv");
    counts.exceptions(std::ios::failbit | std::ios::badbit);
    counts << "t,ordered_solutions\n";
    int below = 0, above = 0, equal = 0, first = witness + 1;
    for (int t : targets) {
        int n = total(t);
        counts << t << ',' << n << '\n';
        if (n == count)
            first = std::min(first, t);
        if (t != witness && t % divisor == 0) {
            below += (n < count);
            above += (n > count);
            equal += (n == count);
        }
    }
    triples.close();
    counts.close();
    std::cout << "Witness " << witness << " has " << total(witness) << " ordered solutions.\n"
              << "Earlier multiples of 35: " << below << " below 79; " << equal << " equal; "
              << above << " above.\n"
              << "Direct cross-check passed for all t from 1 to " << test_limit << ".\n"
              << "Primitive unordered triples stored: " << number_triples << ".\n";
    if (all)
        std::cout << "First positive terminal with exactly 79 solutions: " << first << ".\n";
    if (first != witness || total(witness) != count || equal != 0 || witness % divisor == 0 ||
        below + above != 3182)
        throw std::runtime_error("refutation did not verify");
}
