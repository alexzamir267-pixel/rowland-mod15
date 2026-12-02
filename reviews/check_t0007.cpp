// Independent odd-only sieve for admissible one-step transitions.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

bool prime(unsigned value) {
    if (value < 2) return false;
    for (unsigned divisor = 2; divisor <= value / divisor; ++divisor) {
        if (value % divisor == 0) return false;
    }
    return true;
}

struct Coverage {
    unsigned modulus;
    std::vector<unsigned char> remaining;
    unsigned size = 0;
    unsigned seen = 0;
    unsigned first = 0;

    explicit Coverage(unsigned m) : modulus(m), remaining(m * m) {
        for (unsigned r = 0; r < m; ++r) {
            if (m % 3 == 0 && r % 3 == 1) continue;
            const unsigned shared = std::gcd(r, m);
            unsigned q = 3;
            if (shared > 1) {
                while (shared % q != 0) q += 2;
            }
            for (unsigned label = 0; label < m; ++label) {
                const bool allowed = shared == 1
                    ? std::gcd(label, m) == 1
                    : label == q % m || (label >= 3 && label < q && prime(label) && m % label != 0);
                if (!allowed) continue;
                const unsigned target = (r + label + m - 1) % m;
                auto& entry = remaining[r * m + target];
                assert(entry == 0);
                entry = 1;
                ++size;
            }
        }
    }

    void observe(unsigned c, unsigned successor) {
        auto& entry = remaining[(c % modulus) * modulus + successor % modulus];
        assert(entry != 0);
        if (entry == 1) {
            entry = 2;
            if (++seen == size) first = c;
        }
    }
};

int main(int argc, char** argv) {
    constexpr unsigned cap = 1U << 25;
    unsigned limit = cap;
    if (argc > 2) throw std::invalid_argument("Usage: check_t0007 [upper_bound]");
    if (argc == 2) {
        size_t parsed = 0;
        const std::string argument = argv[1];
        const auto value = std::stoul(argument, &parsed);
        if (parsed != argument.size() || value < 5 || value > cap) {
            throw std::invalid_argument("Expected an integer upper bound between 5 and 33554432");
        }
        limit = static_cast<unsigned>(value);
    }
    std::vector<std::uint16_t> factor(limit / 2 + 1);
    for (unsigned p = 3; p <= limit / p; p += 2) {
        if (factor[p / 2] != 0) continue;
        for (unsigned c = p * p; c <= limit; c += 2 * p) {
            if (factor[c / 2] == 0) factor[c / 2] = static_cast<std::uint16_t>(p);
        }
    }

    std::vector<Coverage> rows;
    std::vector<unsigned> pending;
    for (unsigned m = 3; m <= 105; m += 2) {
        pending.push_back(static_cast<unsigned>(rows.size()));
        rows.emplace_back(m);
    }
    for (unsigned c = 5; c <= limit && !pending.empty(); c += 2) {
        if (c % 3 == 1) continue;
        const unsigned p = factor[c / 2] == 0 ? c : factor[c / 2];
        for (size_t i = 0; i < pending.size();) {
            auto& row = rows[pending[i]];
            row.observe(c, c + p - 1);
            if (row.first != 0) {
                pending[i] = pending.back();
                pending.pop_back();
            } else {
                ++i;
            }
        }
    }
    if (!pending.empty()) {
        std::cerr << "Scan limit reached before full coverage\n";
        return 1;
    }
    std::cout << "m,edge_count,minimal_bound\n";
    for (const auto& row : rows) {
        std::cout << row.modulus << ',' << row.size << ',' << row.first << '\n';
    }
}
