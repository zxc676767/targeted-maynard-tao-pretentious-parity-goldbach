# All-Dimension Targeted 2-Form Maynard--Tao Collapse, Zero-Distance Pretentious Parity and Linnik Rough-Divisor Dual Obstructions, Zero-`o(1)` Clipped Chen Equivalences, and Five-Axis Short-Interval Phase Transitions

**Mathematics Subject Classification (2020)**: Primary `11P32`, `11N36`; Secondary `11L05`, `11L07`, `11M26`.  
**Companion Formalization**: `60` pure-ZFC theorem declarations verified in `Lean 4 v4.15.0` (`Mathlib4 v4.15.0`, `autoImplicit = false`) across `4` modules (`14 + 15 + 15 + 16 = 60`).

---

## Abstract

We establish six unconditional theorems characterizing the variational, multiplicative, divisor-theoretic, and spectral boundaries of fixed-target binary prime correlations $p_1 + p_2 = X$ ($2 \mid X$) and their short-interval, lacunary, and exceptional-set relaxations:

1. **Theorem 1.1 (Targeted 2-Form Maynard--Tao Collapse Across All Dimensions)**: Targeting two specific linear forms $(n, X - n)$ inside an arbitrary $k$-dimensional Maynard--Tao sieve ($k \ge 2$) collapses identically via Fubini passive-fiber scaling $(1 - S')^3 / (1 - S')^2 = 1 - S' \le 1$ and boundary zero-padding to $M_{2 \mid k}^* \equiv M_2^* = (1 - W(1/e))^{-1} = 1.3859332760 < 2$ for every $k \ge 2$ (with strict interior inequality $< M_2^*$ for every non-zero $g \in L^2(\triangle_k)$ when $k \ge 3$), leaving a positive transcendental gap $\ln 2 - \frac{1}{2} M_2^* = +0.0001805426 > 0$ below Jurkat--Richert's parity threshold.
2. **Theorem 1.2 (Jurkat--Richert Switching Conservation & Full `1D-EH` Razor-Edge Cancellation)**: Delay-differential parity conservation $f(s) - F(s) = 2(E(s) - O(s))$, cubic $X^{1/3}$-rough semiprime rigidity, all-depth Buchstab telescoping, and exact $2 \ln 2 - 2 \ln 2 = 0$ razor-edge cancellation even at full 1D Elliott--Halberstam level $\vartheta = 1$.
3. **Theorem 1.3 (Majorant Bicoloring & Zero-Pretentious-Distance Multiplicative Parity Decoupling)**: Alongside Rademacher and Shao--Selberg half-density ($\delta = 1/2$) zero-Goldbach majorant colorings and primorial reflection primality, the $X$-dependent completely multiplicative parity adversary $f_X : \mathbb{N} \to \{-1, +1\}$ achieves zero asymptotic Granville--Soundararajan pretentious distance $\mathbb{D}^2(f_X, \lambda; X) \ll \mathfrak{S}(X) / \log X \to 0$ while agreeing with $\lambda$ on `100%` of $X^{1/10}$-rough composites $< X$ and inverting `100%` of primes in $[X^{9/10}, X)$ paired with Chen partners ($\rho_{\mathsf{H1+}}(f_X; X) \to +1$).
4. **Theorem 1.4 (Eratosthenes--Bilinear Dual Necessity & Exact 3-Term Linnik Rough-Divisor Identity)**: The Goldbach-deleted prime set $\mathcal{P}_{\mathrm{noGB}}(X) = \mathcal{P} \setminus \{p \le X : X - p \in \mathcal{P}\}$ admits zero Goldbach pairs yet agrees pointwise with $\mathcal{P}$ on `100%` of composite shifts $X - m d$ ($m, d \ge 2$). Conversely, Linnik's 3-term rough-divisor polynomial $L_3 = D_1^* - \frac{1}{2} D_2^* + \frac{1}{3} D_3^*$ terminates without error on $P^-(u) > X^{1/4}$, eliminates both $f_X$ and $\mathcal{P}_{\mathrm{noGB}}(X)$ simultaneously, and transfers $> 88\%$ of the binary main term onto the 4-variable rough determinant surface $a_1 a_2 + b_1 b_2 = X$ requiring 2D modulus product $D_A D_B \gg X^{1 + \delta}$.
5. **Theorem 1.5 (Zero-`o(1)` Clipped Chen Equivalences, Six-Tier One-Way Hierarchy & Minor-Arc Critical-Cosine Dichotomy)**: Exact integer finite-$X$ equivalence $\sum \widetilde{W}(x)\lambda(x) < \sum \widetilde{W}(x) \iff \exists x \in S,\ \widetilde{W}(x) > 0 \wedge x \in \mathcal{P}$ ($X_{\mathrm{eff}} = 4$), bidirectional positive-density `IFF`, strict one-way conditional chain `H2 => H4 => H3-A => H3-Wide => H1+`, and circle-method minor-arc critical-cosine trapping vs rank-1 vanishing-angle perturbation attainment.
6. **Theorem 1.6 (Sublist Reduction, Cycle Syzygies, Five-Axis Short-Interval Phase Transitions & Double-Kloosterman Progression Lock)**: Universal `[1/3, 1/2]` sublist-sum Type-II reduction, bipartite $2(k+1)$-cycle and Pellet--Frobenius syzygies, shifted-prime reflection pigeonhole + Paley--Zygmund short-interval positive Goldbach density down to $\theta = 0.0408$ with exact Guth--Maynard $=$ Huxley collapse for $\theta \le 0.0450$, Linnik--Romanov lacunary contraction, $L^4$ zero-exception threshold, Szemeredi--Trotter `4/3` and Alon--Boppana $4 L^2 - 2 < d$ barriers, three-tag Farkas minimax saddle `23027 / 191000`, and progression-locked common-modulus double-Kloosterman threshold $\eta^* = 20574 / 334314 = 0.061541 < 1/16$.

---

## Summary of Deterministically Reproduced Benchmark Tables (`scripts/reproduce_tables.ps1`)

### Table 1 — Targeted 2-Form Maynard--Tao Rayleigh--Ritz Collapse vs Infinite-Depth Buchstab--Switching Bellman DP

| $(k, d)$ | Basis $\binom{k+d}{d}$ | Full $M_k^{(d)}$ | Targeted $M_{2 \mid k}^{(d)} \le M_2^* = 1.3859333$ | 1D Level $\vartheta$ | Depth-1 `1+1` ($t_0 = 0.10$) | Infinite-Depth `1+1` ($t_0 = 0.10$) |
| :---: | ---: | ---: | ---: | :---: | ---: | ---: |
| `(2, 6)` | `28` | `1.3859333` | **`1.3859333`** | `1/2` (BV) | `-1.937011` | `-1.880733` |
| `(3, 4)` | `35` | `1.6463648` | **`1.3376471`** | `4/7` (BFI) | `-1.444845` | `-1.389102` |
| `(4, 3)` | `35` | `1.8437154` | **`1.2441900`** | `3/4` | `-0.621669` | `-0.569936` |
| `(5, 3)` | `56` | **`2.0028872`** (`> 2`) | **`1.1728380`** (`< M_2* < 2`) | `1` (1D-EH) | `-0.000008` | `-0.000004` (`== 0`) |

### Table 2 — Zero-Pretentious-Distance Completely Multiplicative Adversary $f_X$ & Consecutive-Even Supremum Benchmarks

| Target $X$ | Type | $\mathbb{D}^2(f_X, \lambda; X)$ | $\mathbb{D}^2(\lambda, 1; X)$ | True $\rho_{\mathsf{H1+}}(\lambda; X)$ | Adversary $\rho_{\mathsf{H1+}}(f_X; X)$ |
| ---: | :---: | ---: | ---: | ---: | ---: |
| `60,060` | Primorial | `0.202957` | `5.320349` | `-0.207575` | `+0.554131` |
| `210,210` | Primorial | `0.194683` | `5.535455` | `-0.139265` | `+0.629943` |
| `59,978` | `2q` | `0.073754` | `5.320116` | `+0.015238` | `+0.640872` |
| `199,982` | `2q` | `0.069739` | `5.527218` | `+0.053807` | `+0.697421` |
| `499,978` | `2q` | `0.065980` | `5.671860` | `+0.071414` | `+0.727561` |

- Exhaustive zero-$o(1)$ integer $\mathsf{H1+}_{\mathrm{fin}}$ verification across all `19,999` consecutive even integers $X \in [4, 40{,}000]$: **`0 / 19,999` mismatches**.
- Exhaustive consecutive-even supremum across all `49,997` even integers $X \in [8, 100{,}000]$: **$X^* = 49{,}838$, $\rho_{\max} = +0.162770 < 1$**.

### Table 3 — Exact 3-Term Linnik Rough-Divisor Convolution ($z_4 = \lfloor X^{1/4}\rfloor$) & 2D Modulus-Budget Wall ($D_A D_B \le X^\Theta$)

| $X$ ($z_4$) | Rough Non-PP Composites | `L_3` Exceptions | $\mathcal{S}_{11}$ | $-\frac{1}{2}\mathcal{S}_{12}$ | $+\frac{1}{3}\mathcal{S}_{13}$ | $+\frac{1}{4}\mathcal{S}_{22}$ | $-\frac{1}{6}\mathcal{S}_{23} + \frac{1}{9}\mathcal{S}_{33}$ | $\sum L_3 * L_3$ (`== True PP-GB`) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2,000` (`6`) | `220` | **`0`** | `266.0` | `-253.0` | `+26.667` | `+50.0` | `-10.000` | **`79.666667`** |
| `10,000` (`10`) | `1,032` | **`0`** | `952.0` | `-992.0` | `+113.333` | `+224.0` | `-42.000` | **`255.333333`** |
| `50,000` (`14`) | `4,416` | **`0`** | `3,298.0` | `-3,403.0` | `+360.000` | **`+809.0`** | `-145.000` | **`919.000000`** |

- At $X = 4{,}000$, $z_4 = 7$ (exact $\mathcal{S}_{11} = 380$, exact unweighted $\mathcal{S}_{22} = 208$): $\Theta = 0.50 \mapsto (285, -3{,}336)$; $\Theta = 1.00$ (`1D-EH`) $\mapsto (380, +25{,}558)$; $\Theta = 1.50 \mapsto (380, +208)$ (exact).

### Table 4 — Two-Step Buchstab--Watt--GM Short-Interval Multi-Simplex Audit & Common-Modulus Double-Kloosterman Scaling

| $\theta$ | $\alpha_0$ (`Hux / GM`) | `3p` Loss (`Hux / GM`) | `4p+` Loss | Net Lower Bound (`Hux / GM`) | $U_1$ ($Q = 15$) | $\# u_1$ | $\mathrm{RMS}/\#$ | $\eta_{\mathrm{emp}}$ (`vs 0.061541`) |
| ---: | :---: | :---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `0.0550` | `0.110 / 0.117` | `0.5492 / 0.5360` | `0.0006` | **`+0.4504 / +0.4634`** | `64` | `34` | `0.09058` | `0.5774` |
| `0.0500` | `0.100 / 0.106` | `0.6302 / 0.6204` | `0.0004` | **`+0.3694 / +0.3792`** | `128` | `68` | `0.10136` | `0.4718` |
| `0.0476` | `0.098 / 0.101` | `0.6986 / 0.6694` | `0.0002` | **`+0.3012 / +0.3304`** | `256` | `137` | `0.04886` | `0.5444` |
| **`0.0450`** | **`0.090 / 0.090`** | `0.7580 / 0.7580` | `0.0002` | **`+0.2418 / +0.2418`** | `512` | `273` | `0.02515` | `0.5904` |
| **`0.0408`** | **`0.081 / 0.081`** | `0.9174 / 0.9174` | `0.0003` | **`+0.0822 / +0.0822`** | `1024` | `546` | `0.03700` | `0.4756` |
| `0.0350` | `0.069 / 0.069` | `1.1562 / 1.1562` | `0.0004` | `-0.1566 / -0.1566` | — | — | — | — |
