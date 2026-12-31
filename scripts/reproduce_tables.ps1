$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$uid = [Guid]::NewGuid().ToString('N')
$cppPath = Join-Path $env:TEMP ("paper13_repro_" + $uid + ".cpp")
$exePath = Join-Path $env:TEMP ("paper13_repro_" + $uid + ".exe")

$cppCode = @'
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

static void require_true(bool cond, const char* msg) {
    if (not cond) {
        std::fprintf(stderr, "VERIFICATION FAILURE: %s\n", msg);
        std::exit(1);
    }
}

// ============================================================================
// Table 1 Helpers: Simplex Beta, Rayleigh-Ritz, and Bellman Buchstab-Switching DP
// ============================================================================

static double fact_d(int n) {
    double r = 1.0;
    for (int i = 2; i <= n; ++i) r *= static_cast<double>(i);
    return r;
}

static double simplex_beta(const std::vector<int>& a, int b) {
    int sum_a = 0;
    double num = fact_d(b);
    for (int ai : a) {
        num *= fact_d(ai);
        sum_a += ai;
    }
    return num / fact_d(static_cast<int>(a.size()) + b + sum_a);
}

static void gen_multi_indices(int k, int deg, int idx, int rem, std::vector<int>& cur,
                              std::vector<std::vector<int>>& out) {
    if (idx == k) {
        out.push_back(cur);
        return;
    }
    for (int v = 0; v <= rem; ++v) {
        cur[idx] = v;
        gen_multi_indices(k, deg, idx + 1, rem - v, cur, out);
    }
}

static double generalized_top_eig(const std::vector<std::vector<double>>& A,
                                  const std::vector<std::vector<double>>& B) {
    const int n = static_cast<int>(A.size());
    std::vector<std::vector<double>> L(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            double s = B[i][j];
            for (int p = 0; p < j; ++p) s -= L[i][p] * L[j][p];
            if (i == j) L[i][j] = std::sqrt(std::max(1e-18, s));
            else L[i][j] = s / L[j][j];
        }
    }
    std::vector<std::vector<double>> Linv(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i) {
        Linv[i][i] = 1.0 / L[i][i];
        for (int j = 0; j < i; ++j) {
            double s = 0.0;
            for (int p = j; p < i; ++p) s -= L[i][p] * Linv[p][j];
            Linv[i][j] = s / L[i][i];
        }
    }
    std::vector<std::vector<double>> tmp(n, std::vector<double>(n, 0.0));
    std::vector<std::vector<double>> C(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int p = 0; p <= i; ++p) tmp[i][j] += Linv[i][p] * A[p][j];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int p = 0; p <= j; ++p) C[i][j] += tmp[i][p] * Linv[j][p];

    std::vector<double> y(n, 1.0 / std::sqrt(static_cast<double>(n)));
    double eig = 0.0;
    for (int it = 0; it < 600; ++it) {
        std::vector<double> ny(n, 0.0);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) ny[i] += C[i][j] * y[j];
        double norm = 0.0;
        for (double v : ny) norm += v * v;
        norm = std::sqrt(norm);
        eig = norm;
        for (int i = 0; i < n; ++i) y[i] = ny[i] / norm;
    }
    return eig;
}

struct LinearSieve {
    int M = 25000;
    std::vector<double> F_tab;
    std::vector<double> f_tab;
    LinearSieve() : F_tab(20 * M + 1, 1.0), f_tab(20 * M + 1, 1.0) {
        constexpr double kGamma = 0.57721566490153286061;
        const double h = 1.0 / static_cast<double>(M);
        const double two_eg = 2.0 * std::exp(kGamma);
        for (int i = 1; i <= 3 * M; ++i) F_tab[i] = two_eg / (static_cast<double>(i) * h);
        for (int i = 0; i <= 2 * M; ++i) f_tab[i] = 0.0;
        for (int i = 2 * M + 1; i <= 20 * M; ++i) {
            const double s = static_cast<double>(i) * h;
            const double sf =
                (static_cast<double>(i - 1) * h) * f_tab[i - 1] + 0.5 * h * (F_tab[i - 1 - M] + F_tab[i - M]);
            f_tab[i] = sf / s;
            if (i > 3 * M) {
                const double sF =
                    (static_cast<double>(i - 1) * h) * F_tab[i - 1] + 0.5 * h * (f_tab[i - 1 - M] + f_tab[i - M]);
                F_tab[i] = sF / s;
            }
        }
    }
    double F(double s) const {
        constexpr double kGamma = 0.57721566490153286061;
        if (s <= 0.0) return 1e18;
        if (s < 1.0) return 2.0 * std::exp(kGamma) / s;
        if (s >= 20.0) return 1.0;
        const double p = s * static_cast<double>(M);
        const int idx = static_cast<int>(p);
        const double fr = p - static_cast<double>(idx);
        return F_tab[idx] * (1.0 - fr) + F_tab[std::min(20 * M, idx + 1)] * fr;
    }
    double f(double s) const {
        if (s <= 2.0) return 0.0;
        if (s >= 20.0) return 1.0;
        const double p = s * static_cast<double>(M);
        const int idx = static_cast<int>(p);
        const double fr = p - static_cast<double>(idx);
        return f_tab[idx] * (1.0 - fr) + f_tab[std::min(20 * M, idx + 1)] * fr;
    }
};

static inline double quad_inv_u(double u0, double g0, double u1, double g1) {
    return 0.5 * (u0 * g0 + u1 * g1) * (1.0 / u0 - 1.0 / u1);
}

// ============================================================================
// Table 4 Helpers: Short-Interval LVT/Watt/GM & Common-Modulus Double-Kl2
// ============================================================================

static double r_gen_lvt(double lam, double v, double tau, int mode) {
    if (v <= 0.0) return tau;
    double res = tau;
    if (std::abs(lam - 1.0) > 1e-5) res = std::min(res, std::max(lam, tau) - 2.0 * v);
    res = std::min(res, std::max(lam - 2.0 * v, tau + lam - 6.0 * v));
    if (mode == 1) {
        res = std::min(res, std::max({lam - 2.0 * v, 1.6 * lam - 4.0 * v, tau + 0.4 * lam - 4.0 * v}));
    }
    return res;
}

static std::vector<uint8_t> build_pure_lvt(double theta, int mode) {
    std::vector<uint8_t> ok(501, 0);
    const double tau = 1.0 - theta;
    for (int m = 1; m <= 500; ++m) {
        const double a = 0.001 * static_cast<double>(m);
        const double b = 1.0 - a;
        if (a <= theta + 1e-12) {
            ok[static_cast<std::size_t>(m)] = 1;
            continue;
        }
        bool pass = true;
        const int G = 32;
        const int k1max = std::min(30, static_cast<int>(2.1 / a) + 1);
        for (int i = 0; (i <= G) and pass; ++i) {
            const double v1 = (0.5 * a - 1e-3) * static_cast<double>(i) / static_cast<double>(G);
            for (int j = 0; (j <= G) and pass; ++j) {
                const double v2 = (0.5 * b - 1e-3) * static_cast<double>(j) / static_cast<double>(G);
                double best_r = tau;
                for (int k1 = 0; k1 <= k1max; ++k1) {
                    for (int k2 = 0; k2 <= 4; ++k2) {
                        if ((k1 == 0) and (k2 == 0)) continue;
                        const double lam = static_cast<double>(k1) * a + static_cast<double>(k2) * b;
                        if (lam > 2.2) continue;
                        best_r = std::min(
                            best_r,
                            r_gen_lvt(lam, static_cast<double>(k1) * v1 + static_cast<double>(k2) * v2, tau, mode));
                    }
                }
                if ((best_r >= 0.0) and (best_r + 2.0 * (v1 + v2) >= 0.999)) pass = false;
            }
        }
        if (pass) ok[static_cast<std::size_t>(m)] = 1;
    }
    return ok;
}

static double vdc_smooth_slack(double o, double tau) {
    double best_u = 0.0;
    for (int iu = 1; iu <= 80; ++iu) {
        const double u = tau * static_cast<double>(iu) / 80.0;
        if (u <= o) continue;
        double cap_u = 0.5 * (u - o);
        for (int k = 1; k <= 7; ++k) {
            const double denom = std::ldexp(1.0, k + 1) - 2.0;
            cap_u = std::min(cap_u, (u - o) / denom + o * (0.5 - static_cast<double>(k - 1) / denom));
        }
        best_u = std::max(best_u, cap_u);
    }
    return std::min(0.5 * o, best_u);
}

static bool in_lvt_bin(double x, const std::vector<uint8_t>& ok_lvt) {
    const double y = std::min(x, 1.0 - x);
    if (y <= 0.0005) return false;
    const int idx = std::clamp(static_cast<int>(std::llround(y * 1000.0)), 1, 500);
    return ok_lvt[static_cast<std::size_t>(idx)] not_eq 0;
}

static bool tuple_evaluable(const double* y, int k, double theta, const std::vector<uint8_t>& ok_lvt) {
    const double tau = 1.0 - theta;
    const double watt_lim = 0.25 * (1.0 - theta);
    const int full = (1 << k) - 1;
    for (int m = 1; m < full; ++m) {
        double s = 0.0;
        for (int i = 0; i < k; ++i) if ((m >> i) & 1) s += y[i];
        if (in_lvt_bin(s, ok_lvt)) return true;
    }
    for (int m1 = 1; m1 < full; ++m1) {
        double s1 = 0.0;
        for (int i = 0; i < k; ++i) if ((m1 >> i) & 1) s1 += y[i];
        const int rem = full ^ m1;
        for (int m2 = (rem - 1) & rem; m2 > 0; m2 = (m2 - 1) & rem) {
            double s2 = 0.0;
            for (int i = 0; i < k; ++i) if ((m2 >> i) & 1) s2 += y[i];
            const double g = 1.0 - s1 - s2;
            if (g <= watt_lim) {
                const double o = 0.5 * (1.0 - g);
                const double sl = vdc_smooth_slack(o, tau) + theta;
                if (std::abs(s1 - s2) <= 2.0 * sl) return true;
            }
        }
    }
    return false;
}

static double halton(int index, int base) {
    double f = 1.0, r = 0.0;
    while (index > 0) {
        f /= static_cast<double>(base);
        r += f * static_cast<double>(index % base);
        index /= base;
    }
    return r;
}

static long long mod_inv(long long a, long long m) {
    long long t = 0, new_t = 1;
    long long r = m, new_r = ((a % m) + m) % m;
    while (new_r not_eq 0) {
        const long long q = r / new_r;
        const long long tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        const long long tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    return (t < 0) ? (t + m) : t;
}

static double kl2_norm(long long a, long long b, int q) {
    constexpr double kTwoPi = 6.283185307179586476925286766559;
    if (q == 1) return 1.0;
    double s = 0.0;
    const double inv_q = kTwoPi / static_cast<double>(q);
    for (int x = 1; x < q; ++x) {
        if (std::gcd(x, q) not_eq 1) continue;
        const long long ix = mod_inv(x, q);
        const long long num = ((a % q) * x + (b % q) * ix) % q;
        s += std::cos(inv_q * static_cast<double>(num));
    }
    return s / std::sqrt(static_cast<double>(q));
}

int main() {
    // ------------------------------------------------------------------------
    // 1. Table 1: Targeted Maynard-Tao Rayleigh-Ritz Collapse & Bellman DP
    // ------------------------------------------------------------------------
    std::printf("=== [Table 1 / Theorems 1.1 & 1.2] Targeted Maynard-Tao Collapse & Bellman Switching DP ===\n");
    double w = 0.2784645427610738;
    for (int it = 0; it < 20; ++it) {
        const double ew = std::exp(w);
        w -= (w * ew - std::exp(-1.0)) / (ew * (w + 1.0));
    }
    const double m2_star = 1.0 / (1.0 - w);
    const double lambert_gap = std::log(2.0) - 0.5 * m2_star;
    require_true((m2_star > 1.38593327) and (m2_star < 1.38593329), "M2* Lambert-W mismatch");
    require_true(lambert_gap > 0.00018054, "Lambert-W vs ln 2 gap failed");

    struct RRCase { int k; int deg; };
    const std::array<RRCase, 4> rr_cases = {{{2, 6}, {3, 4}, {4, 3}, {5, 3}}};
    for (const auto& cs : rr_cases) {
        std::vector<std::vector<int>> basis;
        std::vector<int> cur(cs.k, 0);
        gen_multi_indices(cs.k, cs.deg, 0, cs.deg, cur, basis);
        const int nb = static_cast<int>(basis.size());
        std::vector<std::vector<double>> B(nb, std::vector<double>(nb, 0.0));
        std::vector<std::vector<double>> A_full(nb, std::vector<double>(nb, 0.0));
        std::vector<std::vector<double>> A_t2(nb, std::vector<double>(nb, 0.0));
        for (int u = 0; u < nb; ++u) {
            for (int v = u; v < nb; ++v) {
                std::vector<int> suv(cs.k);
                for (int r = 0; r < cs.k; ++r) suv[r] = basis[u][r] + basis[v][r];
                B[u][v] = B[v][u] = simplex_beta(suv, 0);
                double jf = 0.0, jt2 = 0.0;
                for (int m = 0; m < cs.k; ++m) {
                    std::vector<int> rem;
                    for (int r = 0; r < cs.k; ++r) if (r not_eq m) rem.push_back(suv[r]);
                    const double denom = static_cast<double>((basis[u][m] + 1) * (basis[v][m] + 1));
                    const double jm = simplex_beta(rem, basis[u][m] + basis[v][m] + 2) / denom;
                    jf += jm;
                    if (m < 2) jt2 += jm;
                }
                A_full[u][v] = A_full[v][u] = jf;
                A_t2[u][v] = A_t2[v][u] = jt2;
            }
        }
        const double mf = generalized_top_eig(A_full, B);
        const double mt = generalized_top_eig(A_t2, B);
        std::printf("  (k=%d, d=%d, basis=%d): Full_M=%.7f | Targeted_M2k=%.7f\n", cs.k, cs.deg, nb, mf, mt);
        require_true(mt <= m2_star + 1e-7, "Targeted 2-form exceeded M2*");
        if (cs.k == 5) require_true((mf > 2.0) and (mt < 1.20), "k=5 full vs targeted separation failed");
    }

    // Bellman Buchstab-Switching DP across vartheta in {0.5, 4/7, 0.75, 1.0}
    const LinearSieve sv;
    constexpr double kGamma = 0.57721566490153286061;
    const double eg = std::exp(-kGamma);
    constexpr int G = 1200;
    constexpr int kAlphaIdx = 72;
    const double h = 1.0 / static_cast<double>(G);
    std::vector<double> hl((G + 1) * (G + 1), 0.0);
    auto idx = [&](int ti, int uj) { return ti * (G + 1) + uj; };
    for (int ti = G - 1; ti >= 0; --ti) {
        const double tau = static_cast<double>(ti) * h;
        const double omt = 1.0 - tau;
        const int j_max = G - ti;
        const int j_half = (G - ti) / 2;
        for (int j = j_max; j >= j_half + 1; --j) hl[idx(ti, j)] = 1.0 / omt;
        if (j_half >= kAlphaIdx) {
            if ((G - ti) % 2 == 0) hl[idx(ti, j_half)] = 1.0 / omt;
            else {
                const double a = static_cast<double>(j_half) * h;
                const double b = 0.5 * omt;
                hl[idx(ti, j_half)] = (1.0 / omt) + (1.0 / omt) * std::log((b * (omt - a)) / (a * (omt - b)));
            }
        }
        for (int j = std::min(j_half, j_max) - 1; j >= kAlphaIdx; --j) {
            const double u0 = static_cast<double>(j) * h;
            const double u1 = static_cast<double>(j + 1) * h;
            hl[idx(ti, j)] = hl[idx(ti, j + 1)] + quad_inv_u(u0, hl[idx(ti + j, j)], u1, hl[idx(ti + j + 1, j + 1)]);
        }
    }
    for (double th : {0.50, 4.0 / 7.0, 0.75, 1.00}) {
        std::vector<double> L_opt((G + 1) * (G + 1), 0.0);
        std::vector<double> U_opt((G + 1) * (G + 1), 1e18);
        auto dL = [&](int ti, int j) {
            const double tau = static_cast<double>(ti) * h;
            const double t = static_cast<double>(j) * h;
            return (th <= tau) ? 0.0 : (eg / t) * sv.f((th - tau) / t);
        };
        auto dU = [&](int ti, int j) {
            const double tau = static_cast<double>(ti) * h;
            const double t = static_cast<double>(j) * h;
            return (th <= tau) ? 1e18 : (eg / t) * sv.F((th - tau) / t);
        };
        for (int ti = G - 1; ti >= 1; --ti) {
            const int j_half = (G - ti) / 2;
            const int j_max = G - ti;
            for (int j = kAlphaIdx; j <= j_max; ++j) {
                if ((j > j_half) or ((j == j_half) and ((G - ti) % 2 == 0))) {
                    L_opt[idx(ti, j)] = 0.0;
                    U_opt[idx(ti, j)] = 2.0 * hl[idx(ti, j)];
                } else {
                    L_opt[idx(ti, j)] = std::max(0.0, dL(ti, j));
                    U_opt[idx(ti, j)] = std::min(dU(ti, j), 2.0 * hl[idx(ti, j)]);
                }
            }
            if ((j_half > kAlphaIdx) and (j_half < j_max)) {
                for (int iter = 0; iter < 3; ++iter) {
                    for (int j = kAlphaIdx; j < j_half; ++j) {
                        const double u0 = static_cast<double>(j) * h, u1 = static_cast<double>(j + 1) * h;
                        const double ui = quad_inv_u(u0, U_opt[idx(ti + j, j)], u1, U_opt[idx(ti + j + 1, j + 1)]);
                        const double li = quad_inv_u(u0, L_opt[idx(ti + j, j)], u1, L_opt[idx(ti + j + 1, j + 1)]);
                        L_opt[idx(ti, j + 1)] = std::max(L_opt[idx(ti, j + 1)], L_opt[idx(ti, j)] - ui);
                        U_opt[idx(ti, j + 1)] = std::min(U_opt[idx(ti, j + 1)], U_opt[idx(ti, j)] - li);
                    }
                    for (int j = j_half - 1; j >= kAlphaIdx; --j) {
                        const double u0 = static_cast<double>(j) * h, u1 = static_cast<double>(j + 1) * h;
                        const double li = quad_inv_u(u0, L_opt[idx(ti + j, j)], u1, L_opt[idx(ti + j + 1, j + 1)]);
                        const double ui = quad_inv_u(u0, U_opt[idx(ti + j, j)], u1, U_opt[idx(ti + j + 1, j + 1)]);
                        L_opt[idx(ti, j)] = std::max(L_opt[idx(ti, j)], L_opt[idx(ti, j + 1)] + li);
                        U_opt[idx(ti, j)] = std::min(U_opt[idx(ti, j)], U_opt[idx(ti, j + 1)] + ui);
                    }
                }
            }
        }
        double d1_w = 0.0, inf_w = 0.0;
        for (int j = G / 10; j < G / 3; ++j) {
            const double u0 = static_cast<double>(j) * h, u1 = static_cast<double>(j + 1) * h;
            d1_w += quad_inv_u(u0, std::min(dU(j, j), 2.0 * hl[idx(j, j)]),
                               u1, std::min(dU(j + 1, j + 1), 2.0 * hl[idx(j + 1, j + 1)]));
            inf_w += quad_inv_u(u0, U_opt[idx(j, j)], u1, U_opt[idx(j + 1, j + 1)]);
        }
        const double dep1 = dL(0, G / 10) - d1_w - 2.0 * std::log(2.0);
        const double inf1 = dL(0, G / 10) - inf_w - 2.0 * std::log(2.0);
        std::printf("  vartheta=%.6f: Depth1=%.6f | InfDepth=%.6f\n", th, dep1, inf1);
        if (std::abs(th - 1.0) < 1e-9) require_true(std::abs(inf1) < 5e-5, "1D-EH razor-edge mismatch");
    }

    // ------------------------------------------------------------------------
    // 2. Table 2: Zero-Pretentious-Distance Adversary f_X & Exhaustive [4..100,000]
    // ------------------------------------------------------------------------
    std::printf("\n=== [Table 2 / Theorems 1.3 & 1.5] Pretentious Adversary f_X & Exhaustive Supremum ===\n");
    constexpr int kMaxSieve = 500000;
    std::vector<int> spf(kMaxSieve + 1, 0);
    std::vector<int> mu(kMaxSieve + 1, 0);
    std::vector<int8_t> liouv(kMaxSieve + 1, 1);
    mu[1] = 1;
    std::vector<int> primes;
    for (int i = 2; i <= kMaxSieve; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            primes.push_back(i);
            mu[i] = -1;
        }
        for (int p : primes) {
            if ((p > spf[i]) or (1LL * i * p > kMaxSieve)) break;
            spf[i * p] = p;
            mu[i * p] = (p == spf[i]) ? 0 : -mu[i];
        }
        liouv[i] = static_cast<int8_t>(-liouv[i / spf[i]]);
    }

    for (int X : {60060, 210210, 59978, 199982, 499978}) {
        const double z10 = std::pow(static_cast<double>(X), 0.10);
        const double z33 = std::pow(static_cast<double>(X), 1.0 / 3.0);
        const double z90 = std::pow(static_cast<double>(X), 0.90);
        std::vector<double> w_plus(X + 1, 0.0);
        long long pmax_exc = 0;
        for (int n = 2; n <= X - 2; ++n) {
            if (std::gcd(n, X) not_eq 1) continue;
            if (static_cast<double>(spf[n]) <= z10) continue;
            int tmp = n, r = 0, s = 0, pmax = 1;
            while (tmp > 1) {
                const int p = spf[tmp];
                pmax = std::max(pmax, p);
                if (static_cast<double>(p) <= z33) ++r;
                else ++s;
                tmp /= p;
            }
            if ((spf[n] not_eq n) and (static_cast<double>(pmax) >= z90)) ++pmax_exc;
            w_plus[n] = std::max(0.0, 1.0 - 0.5 * static_cast<double>(r) - ((r == 1 and s == 2) ? 0.5 : 0.0));
        }
        std::vector<int8_t> f_ab(X + 1, 1);
        double d2_f = 0.0, d2_1 = 0.0;
        for (int i = 2; i <= X; ++i) {
            if (spf[i] == i) {
                d2_1 += 2.0 / static_cast<double>(i);
                const bool flip = ((static_cast<double>(i) >= z90) and (i <= X - 2) and
                                   (std::gcd(i, X) == 1) and (w_plus[X - i] > 0.0));
                f_ab[i] = flip ? 1 : -1;
                if (flip) d2_f += 2.0 / static_cast<double>(i);
            } else {
                f_ab[i] = static_cast<int8_t>(f_ab[spf[i]] * f_ab[i / spf[i]]);
            }
        }
        double s_den = 0.0, s_tr = 0.0, s_ab = 0.0;
        for (int n = 2; n <= X - 2; ++n) {
            if ((w_plus[n] > 0.0) and (w_plus[X - n] > 0.0)) {
                const double ww = w_plus[n] * w_plus[X - n];
                s_den += ww;
                s_tr += static_cast<double>(liouv[n]) * ww;
                s_ab += static_cast<double>(f_ab[n]) * ww;
            }
        }
        require_true(pmax_exc == 0, "Composite rough P^+(n) >= X^0.9 exception");
        std::printf("  X=%6d: D2(f,lam)=%.6f | D2(lam,1)=%.6f | rho_true=%+.6f | rho_fX=%+.6f\n",
                    X, d2_f, d2_1, s_tr / s_den, s_ab / s_den);
    }

    // Exhaustive [4..100,000] zero-o(1) IFF & supremum
    constexpr int kExMax = 100000;
    struct FacInfo { uint8_t cnt = 0; int8_t lv = 1; std::array<int, 8> pf{}; };
    std::vector<FacInfo> fac(kExMax + 1);
    for (int n = 2; n <= kExMax; ++n) {
        int tmp = n;
        uint8_t c = 0;
        while (tmp > 1) {
            if (c < 8) fac[n].pf[c] = spf[tmp];
            ++c;
            tmp /= spf[tmp];
        }
        fac[n].cnt = c;
        fac[n].lv = (c % 2 == 0) ? 1 : -1;
    }
    long long iff_err = 0;
    double max_rho = -2.0;
    int argmax_X = 0;
    std::vector<float> wp_fast(kExMax + 1, 0.0f);
    std::vector<int> supp;
    supp.reserve(20000);
    for (int X = 4; X <= kExMax; X += 2) {
        const int z10f = static_cast<int>(std::floor(std::pow(static_cast<double>(X), 0.10)));
        const int z33f = static_cast<int>(std::floor(std::pow(static_cast<double>(X), 1.0 / 3.0)));
        std::array<int, 8> xp{};
        int xpc = 0;
        int tx = X;
        while ((tx & 1) == 0) tx >>= 1;
        while (tx > 1) {
            const int p = spf[tx];
            xp[xpc++] = p;
            while (tx % p == 0) tx /= p;
        }
        supp.clear();
        for (int n = 3; n <= X - 3; n += 2) {
            if ((spf[n] <= z10f) or (fac[n].cnt > 3)) continue;
            bool cop = true;
            for (int k = 0; k < xpc; ++k) if (n % xp[k] == 0) { cop = false; break; }
            if (not cop) continue;
            int r = 0, s = 0;
            for (uint8_t j = 0; j < fac[n].cnt; ++j) {
                if (fac[n].pf[j] <= z33f) ++r;
                else ++s;
            }
            const float wv = std::max(0.0f, 1.0f - 0.5f * static_cast<float>(r) - ((r == 1 and s == 2) ? 0.5f : 0.0f));
            if (wv > 0.0f) {
                wp_fast[n] = wv;
                supp.push_back(n);
            }
        }
        double s_den = 0.0, s_lam = 0.0;
        bool has_gb = false;
        for (int n : supp) {
            const float wm = wp_fast[X - n];
            if (wm > 0.0f) {
                const double ww = static_cast<double>(wp_fast[n]) * static_cast<double>(wm);
                s_den += ww;
                s_lam += static_cast<double>(fac[n].lv) * ww;
                if ((spf[n] == n) and (spf[X - n] == (X - n))) has_gb = true;
            }
        }
        for (int n : supp) wp_fast[n] = 0.0f;
        const bool h1_ok = ((s_den > 0.0) and (s_lam < s_den - 1e-12));
        if (h1_ok not_eq has_gb) ++iff_err;
        if (h1_ok and (X >= 8)) {
            const double rho = s_lam / s_den;
            if (rho > max_rho) {
                max_rho = rho;
                argmax_X = X;
            }
        }
    }
    std::printf("  Exhaustive [4..100,000]: iff_err=%lld | argmax_X=%d | max_rho=%+.6f\n",
                iff_err, argmax_X, max_rho);
    require_true((iff_err == 0) and (argmax_X == 49838) and (std::abs(max_rho - 0.162770) < 2e-6),
                 "Exhaustive [4..100,000] IFF or supremum mismatch");

    // ------------------------------------------------------------------------
    // 3. Table 3: Exact 3-Term Linnik Rough-Divisor Identity & 2D Modulus Wall
    // ------------------------------------------------------------------------
    std::printf("\n=== [Table 3 / Theorem 1.4] 3-Term Linnik Rough-Divisor Convolution & 2D Modulus Wall ===\n");
    auto pp_exp = [&](int u) -> int {
        if (u < 2) return 0;
        const int p = spf[u];
        int r = 0, cur = u;
        while (cur % p == 0) { cur /= p; ++r; }
        return (cur == 1) ? r : 0;
    };
    for (int X : {2000, 10000, 50000}) {
        const int z = static_cast<int>(std::floor(std::pow(static_cast<double>(X), 0.25)));
        std::vector<uint8_t> rough(X, 0);
        std::vector<int> d1(X, 0), d2(X, 0), d3(X, 0);
        for (int u = z + 1; u < X; ++u) if (spf[u] > z) { rough[u] = 1; d1[u] = 1; }
        for (int m1 = z + 1; m1 < X; ++m1) {
            if (not rough[m1]) continue;
            for (int m2 = z + 1; 1LL * m1 * m2 < X; ++m2) {
                if (not rough[m2]) continue;
                d2[m1 * m2] += 1;
                for (int m3 = z + 1; 1LL * m1 * m2 * m3 < X; ++m3) {
                    if (not rough[m3]) continue;
                    d3[m1 * m2 * m3] += 1;
                }
            }
        }
        int exc = 0;
        double conv_l3 = 0.0, true_pp = 0.0, s11 = 0.0, s12 = 0.0, s22 = 0.0;
        for (int u = z + 1; u < X - z; ++u) {
            const double lu = d1[u] - 0.5 * d2[u] + (1.0 / 3.0) * d3[u];
            const int ru = rough[u] ? pp_exp(u) : 0;
            const double tu = (ru > 0) ? (1.0 / static_cast<double>(ru)) : 0.0;
            if (std::abs(lu - tu) > 1e-12) ++exc;
            const int v = X - u;
            const double lv = d1[v] - 0.5 * d2[v] + (1.0 / 3.0) * d3[v];
            conv_l3 += lu * lv;
            const int rv = rough[v] ? pp_exp(v) : 0;
            if ((ru > 0) and (rv > 0)) true_pp += 1.0 / static_cast<double>(ru * rv);
            s11 += d1[u] * d1[v];
            s12 += -0.5 * (d1[u] * d2[v] + d2[u] * d1[v]);
            s22 += 0.25 * (d2[u] * d2[v]);
        }
        std::printf("  X=%5d (z=%2d): exc=%d | S11=%.1f | -S12/2=%.1f | +S22/4=%.1f | Conv=%.6f\n",
                    X, z, exc, s11, s12, s22, conv_l3);
        require_true((exc == 0) and (std::abs(conv_l3 - true_pp) < 1e-9), "Linnik L3 identity failed");
    }

    // 2D Modulus Budget at X0 = 4000, z0 = 7 across Theta in {0.50, 1.00, 1.50}
    const int X0 = 4000, z0 = 7;
    std::vector<int> z_sqf;
    for (int d = 1; d <= 210; ++d) {
        if (mu[d] == 0) continue;
        int t = d;
        bool ok = true;
        while (t > 1) { if (spf[t] > z0) ok = false; t /= spf[t]; }
        if (ok) z_sqf.push_back(d);
    }
    for (double theta : {0.50, 1.00, 1.50}) {
        const double max_p = std::pow(static_cast<double>(X0), theta);
        long long tr11 = 0;
        for (int dA : z_sqf) {
            for (int dB : z_sqf) {
                if (static_cast<double>(1LL * dA * dB) > max_p + 1e-9) continue;
                long long cnt = 0;
                for (int u = ((z0 / dA) + 1) * dA; u < X0 - z0; u += dA) if ((X0 - u) % dB == 0) ++cnt;
                tr11 += 1LL * mu[dA] * mu[dB] * cnt;
            }
        }
        const int lim_D = std::min(44100, static_cast<int>(max_p) + 1);
        std::vector<std::vector<int>> wD(lim_D + 1);
        for (int d1 : z_sqf) {
            for (int d2 : z_sqf) {
                const long long D = 1LL * d1 * d2;
                if (D > lim_D) continue;
                if (wD[D].empty()) wD[D].assign(X0, 0);
                const int sgn = mu[d1] * mu[d2];
                for (int a1 = ((z0 / d1) + 1) * d1; a1 < X0; a1 += d1)
                    for (int a2 = ((z0 / d2) + 1) * d2; 1LL * a1 * a2 < X0; a2 += d2)
                        wD[D][a1 * a2] += sgn;
            }
        }
        std::vector<int> nzD;
        for (int D = 1; D <= lim_D; ++D) if (not wD[D].empty()) nzD.push_back(D);
        long long tr22 = 0;
        for (int DA : nzD) {
            for (int DB : nzD) {
                if (static_cast<double>(1LL * DA * DB) > max_p + 1e-9) continue;
                long long c = 0;
                for (int u = z0 + 1; u < X0 - z0; ++u) c += 1LL * wD[DA][u] * wD[DB][X0 - u];
                tr22 += c;
            }
        }
        std::printf("  Theta=%.2f: Trunc_S11=%lld | Trunc_S22=%lld\n", theta, tr11, tr22);
        if (std::abs(theta - 1.00) < 1e-9) require_true((tr11 == 380) and (tr22 == 25558), "Theta=1.00 2D wall mismatch");
        if (std::abs(theta - 1.50) < 1e-9) require_true((tr11 == 380) and (tr22 == 208), "Theta=1.50 exact S22 mismatch");
    }

    // ------------------------------------------------------------------------
    // 4. Table 4: Short-Interval Multi-Simplex Audit & Double-Kloosterman Scaling
    // ------------------------------------------------------------------------
    std::printf("\n=== [Table 4 / Theorem 1.6] Short-Interval Multi-Simplex & Common-Modulus Double-Kl2 ===\n");
    const std::array<int, 5> bases = {2, 3, 5, 7, 11};
    constexpr int kSamples = 25000;
    for (double theta : {0.0550, 0.0500, 0.0476, 0.0450, 0.0408, 0.0350}) {
        double lb_modes[2] = {0.0, 0.0};
        for (int mode : {0, 1}) {
            const auto ok_lvt = build_pure_lvt(theta, mode);
            int bmax = 0;
            for (int m = 1; m <= 500; ++m) if (ok_lvt[static_cast<std::size_t>(m)] and (m == bmax + 1)) bmax = m;
            const double alpha0 = std::max(theta, 0.001 * static_cast<double>(bmax));
            const double type1_ext = 0.5 * (1.0 + theta) - 0.002;
            double loss_3p = 0.0, loss_4p = 0.0;
            for (int k = 3; k <= 6; ++k) {
                if (static_cast<double>(k) * alpha0 >= 1.0) continue;
                const double R = 1.0 - static_cast<double>(k) * alpha0;
                const double vol_ord = std::pow(R, k - 1) / (fact_d(k - 1) * fact_d(k));
                double sum_lk = 0.0;
                std::array<double, 7> cuts{}, y{};
                for (int s = 1; s <= kSamples; ++s) {
                    cuts[0] = 0.0;
                    for (int d = 0; d < k - 1; ++d) cuts[static_cast<std::size_t>(d + 1)] = halton(s, bases[static_cast<std::size_t>(d)]);
                    cuts[static_cast<std::size_t>(k)] = 1.0;
                    for (int a = 2; a < k; ++a) {
                        const double key = cuts[static_cast<std::size_t>(a)];
                        int b = a - 1;
                        while ((b >= 1) and (cuts[static_cast<std::size_t>(b)] > key)) {
                            cuts[static_cast<std::size_t>(b + 1)] = cuts[static_cast<std::size_t>(b)];
                            --b;
                        }
                        cuts[static_cast<std::size_t>(b + 1)] = key;
                    }
                    double py = 1.0;
                    for (int i = 0; i < k; ++i) {
                        const double yi = alpha0 + R * (cuts[static_cast<std::size_t>(i + 1)] - cuts[static_cast<std::size_t>(i)]);
                        y[static_cast<std::size_t>(i)] = yi;
                        py *= yi;
                    }
                    for (int a = 1; a < k; ++a) {
                        const double key = y[static_cast<std::size_t>(a)];
                        int b = a - 1;
                        while ((b >= 0) and (y[static_cast<std::size_t>(b)] > key)) {
                            y[static_cast<std::size_t>(b + 1)] = y[static_cast<std::size_t>(b)];
                            --b;
                        }
                        y[static_cast<std::size_t>(b + 1)] = key;
                    }
                    int uneval = 0;
                    const bool dir_ev = tuple_evaluable(y.data(), k, theta, ok_lvt);
                    for (int j = 1; j < k; ++j) {
                        const double p1 = y[static_cast<std::size_t>(j)];
                        if ((p1 < 0.5) and (not in_lvt_bin(p1, ok_lvt))) {
                            if (not dir_ev) {
                                const bool rev4 = ((k >= 4) and (y[0] + p1 + y[0] <= type1_ext));
                                if (not rev4) ++uneval;
                            }
                        }
                    }
                    if (uneval > 0) sum_lk += static_cast<double>(uneval) / py;
                }
                const double lk = vol_ord * (sum_lk / static_cast<double>(kSamples));
                if (k == 3) loss_3p += lk;
                else loss_4p += lk;
            }
            lb_modes[mode] = 1.0 - (loss_3p + loss_4p);
        }
        std::printf("  theta=%.4f: LB_Hux=%+.4f | LB_GM=%+.4f\n", theta, lb_modes[0], lb_modes[1]);
        if (theta <= 0.0450 + 1e-9) {
            require_true(std::abs(lb_modes[0] - lb_modes[1]) < 1e-12, "GM == Huxley collapse failed below 0.0450");
        }
        if (std::abs(theta - 0.0408) < 1e-9) require_true(lb_modes[1] > 0.08, "theta=0.0408 positive density failed");
    }

    // Progression-locked double-Kloosterman scaling
    double max_mult_err = 0.0;
    for (int u1 = 11; u1 <= 80; ++u1) {
        if (std::gcd(u1, 35) not_eq 1) continue;
        const double lhs = kl2_norm(19, 3, u1 * 5) * kl2_norm(19, 3, u1 * 7);
        const long long i5 = mod_inv(5, u1), i7 = mod_inv(7, u1), iu5 = mod_inv(u1, 5), iu7 = mod_inv(u1, 7);
        const double rhs = kl2_norm(19, 3 * ((i5 * i5) % u1), u1) * kl2_norm(19, 3 * ((i7 * i7) % u1), u1) *
                           kl2_norm(19, 3 * ((iu5 * iu5) % 5), 5) * kl2_norm(19, 3 * ((iu7 * iu7) % 7), 7);
        max_mult_err = std::max(max_mult_err, std::abs(lhs - rhs));
    }
    require_true(max_mult_err < 1e-13, "Twisted multiplicativity progression lock failed");
    for (int U1 : {64, 128, 256, 512, 1024}) {
        double sq_g = 0.0;
        int v_cnt = 0;
        for (int ai = 0; ai < 12; ++ai) {
            const long long a = 7 + 4 * ai;
            double g_tot = 0.0;
            int vt = 0;
            for (int c = 1; c < 15; ++c) {
                if (std::gcd(c, 15) not_eq 1) continue;
                const long long ic3 = mod_inv(c, 3), ic5 = mod_inv(c, 5);
                const double out_c = kl2_norm(a, (ic3 * ic3) % 3, 3) * kl2_norm(a, (ic5 * ic5) % 5, 5);
                double sc = 0.0;
                for (int u1 = U1; u1 < 2 * U1; ++u1) {
                    if (u1 % 15 not_eq c) continue;
                    const long long iq3 = mod_inv(3, u1), iq5 = mod_inv(5, u1);
                    sc += kl2_norm(a, (iq3 * iq3) % u1, u1) * kl2_norm(a, (iq5 * iq5) % u1, u1);
                    ++vt;
                }
                g_tot += out_c * sc;
            }
            v_cnt = vt;
            sq_g += g_tot * g_tot;
        }
        const double rms_rat = std::sqrt(sq_g / 12.0) / static_cast<double>(v_cnt);
        const double emp_eta = -std::log(rms_rat) / std::log(static_cast<double>(U1));
        std::printf("  U1=%4d (valid=%3d): RMS/cnt=%.5f | Emp_eta=%.4f\n", U1, v_cnt, rms_rat, emp_eta);
        require_true(emp_eta > 0.40, "Empirical common-modulus double-Kl2 exponent below 0.40");
    }

    std::printf("\nALL C++20 TABLE 1--4 NUMERICAL ASSERTIONS PASSED\n");
    return 0;
}
'@

try {
    [System.IO.File]::WriteAllText($cppPath, $cppCode, [System.Text.Encoding]::UTF8)
    & g++ -std=c++20 -O2 -Wall -Wextra -Werror $cppPath -o $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "g++ compilation of Paper 13 C++20 reproduction suite failed"
    }
    & $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "C++20 numerical reproduction binary exited with non-zero code"
    }
} finally {
    if (Test-Path -LiteralPath $cppPath) { Remove-Item -LiteralPath $cppPath -Force }
    if (Test-Path -LiteralPath $exePath) { Remove-Item -LiteralPath $exePath -Force }
}

Write-Output ""
Write-Output "=== [Manuscript & Lean Repository Static Audit] ==="

$texPath = Join-Path $repoRoot "paper\targeted_maynard_tao_pretentious_parity_goldbach.tex"
if (-not (Test-Path -LiteralPath $texPath)) {
    throw "Missing LaTeX manuscript at $texPath"
}
$texBytes = [System.IO.File]::ReadAllBytes($texPath)
$nonAsciiCount = 0
foreach ($b in $texBytes) {
    if ($b -gt 127) { $nonAsciiCount++ }
}
$texText = [System.IO.File]::ReadAllText($texPath, [System.Text.Encoding]::UTF8)
$texLines = ($texText -split "`n").Count
$braceDepth = 0
for ($i = 0; $i -lt $texText.Length; $i++) {
    $ch = $texText[$i]
    $prev = if ($i -gt 0) { $texText[$i - 1] } else { [char]0 }
    if (($ch -eq '{') -and ($prev -ne '\')) { $braceDepth++ }
    elseif (($ch -eq '}') -and ($prev -ne '\')) { $braceDepth-- }
}
$beginCount = ([regex]::Matches($texText, '\\begin\{([a-zA-Z0-9\*]+)\}')).Count
$endCount = ([regex]::Matches($texText, '\\end\{([a-zA-Z0-9\*]+)\}')).Count
$thmCount = ([regex]::Matches($texText, '\\begin\{theorem\}')).Count

$labels = New-Object 'System.Collections.Generic.HashSet[string]'
foreach ($m in ([regex]::Matches($texText, '\\label\{([^}]+)\}'))) {
    [void]$labels.Add($m.Groups[1].Value)
}
$missingRefs = 0
foreach ($m in ([regex]::Matches($texText, '\\(?:eq)?ref\{([^}]+)\}'))) {
    if (-not $labels.Contains($m.Groups[1].Value)) {
        Write-Output ("  Missing label ref: " + $m.Groups[1].Value)
        $missingRefs++
    }
}
$bibitems = New-Object 'System.Collections.Generic.HashSet[string]'
foreach ($m in ([regex]::Matches($texText, '\\bibitem\{([^}]+)\}'))) {
    [void]$bibitems.Add($m.Groups[1].Value)
}
$missingCites = 0
foreach ($m in ([regex]::Matches($texText, '\\cite(?:\[[^\]]*\])?\{([^}]+)\}'))) {
    foreach ($ck in ($m.Groups[1].Value -split ',')) {
        $k = $ck.Trim()
        if (($k.Length -gt 0) -and (-not $bibitems.Contains($k))) {
            Write-Output ("  Missing bibitem cite: " + $k)
            $missingCites++
        }
    }
}
$forbiddenManuscriptHits = 0
foreach ($badStr in @('Author Name', 'OpenAIMath2026', 'goldbach.tech', 'GoldbachStage38')) {
    if ($texText.Contains($badStr)) {
        Write-Output ("  Forbidden manuscript token: " + $badStr)
        $forbiddenManuscriptHits++
    }
}

Write-Output ("  LaTeX lines={0} | theorems={1} | NonASCII={2} | begin-end={3} | BraceDepth={4} | MissingRefs={5} | MissingCites={6} | BibItems={7} | BadTokens={8}" -f $texLines, $thmCount, $nonAsciiCount, ($beginCount - $endCount), $braceDepth, $missingRefs, $missingCites, $bibitems.Count, $forbiddenManuscriptHits)
if (($texLines -lt 340) -or ($texLines -gt 650) -or ($thmCount -ne 6) -or ($nonAsciiCount -ne 0) -or ($beginCount -ne $endCount) -or ($braceDepth -ne 0) -or ($missingRefs -ne 0) -or ($missingCites -ne 0) -or ($bibitems.Count -lt 18) -or ($forbiddenManuscriptHits -ne 0)) {
    throw "LaTeX audit failed"
}

$leanFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -Filter "*.lean" | Where-Object {
    ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$leanThmTotal = 0
$forbiddenTokenHits = 0
$forbiddenTokens = @('sorry', 'admit', 'native_decide', 'GoldbachStage38')
foreach ($lf in $leanFiles) {
    $txt = [System.IO.File]::ReadAllText($lf.FullName, [System.Text.Encoding]::UTF8)
    $leanThmTotal += ([regex]::Matches($txt, '(?m)^theorem\s+')).Count
    foreach ($tok in $forbiddenTokens) {
        if ($txt -match ("\b" + [regex]::Escape($tok) + "\b")) {
            Write-Output ("  Forbidden token {0} in {1}" -f $tok, $lf.Name)
            $forbiddenTokenHits++
        }
    }
    if ($lf.Name -ne 'VerifyPaper13Axioms.lean') {
        if (($txt -match '(?m)^axiom\s+') -or ($txt -match '(?m)^opaque\s+')) {
            $forbiddenTokenHits++
        }
    }
}
Write-Output ("  Lean files={0} | Lean theorems={1} | ForbiddenTokenHits={2}" -f $leanFiles.Count, $leanThmTotal, $forbiddenTokenHits)
if (($leanThmTotal -ne 60) -or ($forbiddenTokenHits -ne 0)) {
    throw "Lean static audit failed"
}

$allRepoFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -File | Where-Object {
    ($_.FullName -notmatch '\\\.git\\') -and ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$bangCount = 0
foreach ($rf in $allRepoFiles) {
    $content = [System.IO.File]::ReadAllText($rf.FullName, [System.Text.Encoding]::UTF8)
    foreach ($ch in $content.ToCharArray()) {
        $cp = [int][char]$ch
        if (($cp -eq 33) -or ($cp -eq 65281)) {
            Write-Output ("  Bang found in " + $rf.FullName)
            $bangCount++
        }
    }
}
Write-Output ("  ScannedRepoFiles={0} | BANG_COUNT={1}" -f $allRepoFiles.Count, $bangCount)
if ($bangCount -ne 0) {
    throw "Exclamation mark codepoint audit failed"
}

Write-Output "ALL PAPER 13 REPRODUCTION AND AUDIT CHECKS PASSED"
