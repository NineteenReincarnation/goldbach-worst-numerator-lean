# Vaughan Tail Reductions, Localized Dispersion, and Barrier Analysis

This note documents the verified partial results formalized in [VaughanBandTailReduction.lean](../lean/Conjectures/Goldbach/VaughanBandTailReduction.lean) (14 main theorems) and [DispersionSpikeReduction.lean](../lean/Conjectures/Goldbach/DispersionSpikeReduction.lean) (37 public theorems) for `L-goldbach-worst-numerator-quadratic-mean`, together with quantitative barriers explaining why the remaining gap to $N^{23/12+\eta}$ lies beyond standard $L^2$/bilinear/character reductions.

All Lean theorems below are completely sorry-free under Lean 4.36.0 and the pinned Mathlib commit (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), depending strictly on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. Vaughan Band & Pure-Prime Double-Sum Reductions (`VaughanBandTailReduction.lean`)

The module closes every prose reduction described in the repository README and introduces sharper parameterizations wired directly into the large-numerator cut `Conjectures.Cuts.Task62d5ff312e34770dc228a989` (which already bounds the contribution of band moduli having at least $N^{11/60}$ reduced numerators with $|S(N, b/q)| > N^{3/4}$ by $N^{23/12+\eta}/2$):

| Theorem(s) | Formalized Result |
| :--- | :--- |
| `card_divisors_le_rpow`, `card_divisors_le_of_le` | Self-contained divisor bound $d(n) \le C_\varepsilon n^\varepsilon$. |
| `general_typeI_terms_bound`, `mangoldtSum_sub_typeII_bound` | Pointwise $98 (\log\text{-scale})^2 N^{17/24}$ and $L^2(\mathrm{band}\,N)$ bound $N^{23/12+\delta}$ for short + Type I terms whenever $U, V, UV \le N^{17/24}$. |
| `vaughan_typeII_power_energy_le`, `cube_typeII_power_energy_eventually`, `general_typeII_power_energy_eventually` | Higher prime powers in the Vaughan Type II factor bounded by $N^{17/9+\delta}$ at $U=V=\lfloor N^{1/3}\rfloor$ (saving $N^{1/36}$ below $N^{23/12}$), and by $N^{23/12+\delta}$ for any schedule with $V(N)\ge N^{1/4}$. |
| `vaughan_prime_typeII_split`, `short_divisor_prime_bound_uv`, `short_divisor_prime_energy_eventually` | Exact bijection splitting prime Type II at $r = dp \le \min(A, N)$, plus $L^2(\mathrm{band}\,N)$ bound $N^{23/12+\delta}$ for $r \le A = \lfloor N^{17/24}\rfloor$. |
| `longDivisorPrimePart_cube_support`, `general_vaughan_band_reduction_iff`, `cube_vaughan_reduction_iff` | Lossless $\iff$ equivalence between the frozen target and `longDivisorPrimePartUV` restricted to `lowBand N` (moduli with $< N^{11/60}$ large numerators), with explicit triple bounds $d \le \lfloor N^{1/3}\rfloor$, $p > N^{3/8}$ prime, $2 \le k < N^{7/24}$, $dpk \le N$. |
| `asymmetric_vaughan_reduction_iff` | Slack-free asymmetric cutoff $U = \lfloor N^{1/4}\rfloor$, $V = \lfloor N^{11/24}\rfloor$ (using the full $UV \le N^{17/24}$ Type I budget and raising the prime cutoff from $N^{3/8}$ to $N^{11/24}$). |
| `double_prime_tail_pointwise_bound`, `double_prime_tail_error_energy`, `double_prime_tail_reduction_iff` | Pure-prime double-sum reduction at $U = 1, V = \lfloor N^{17/24}\rfloor$: eliminates the divisor variable $d$, Möbius weight $\mu(d)$, and divisor bound completely, establishing a lossless $\iff$ equivalence with `doublePrimeTail N` over `lowBand N` ($2 \le k \le \lfloor N^{7/24}\rfloor$, $p > \lfloor N^{17/24}\rfloor$ prime, $kp \le N$). |
| `vaughan_triple_vs_double_tail_energy`, `doublePrimeTail_dilated_numerators_inj` | Unconditional $L^2(\mathrm{band}\,N)$ equivalence between the cube-root triple remainder and $-\mathrm{doublePrimeTail}\,N$ (error $\le N^{23/12+\delta}$), plus injectivity of dilated numerators $k \mapsto (a(q)k)\bmod q$ into $(\mathbb{Z}/q\mathbb{Z})^\times$ for $N \ge 32$. |

---

## 2. Localized Spike Dispersion & `GapResidueKernel` Integration (`DispersionSpikeReduction.lean`)

The module unifies the bad-numerator cuts, localizes the fourth-moment dispersion reduction to spike moduli, eliminates odd prime gaps unconditionally, and wires `GapResidueKernel` directly to `WorstNumeratorQuadraticMean`:

1. **High-energy & generalized bad-numerator unification**:
   - `high_energy_card_bound`, `high_energy_band_bound`, `dense_bad_numerators_subset_high_energy`, `dense_bad_numerators_general`: Since $8/5 + 1/12 = 101/60$, bounding all band moduli with denominator energy $D(N, q) \ge N^{101/60}$ via `AnalyticLargeSieve` and `Task4251c7d2ab587801b0b6fa1b` strictly generalizes `Task62d5ff312e34770dc228a989` ($\theta = 3/4, \beta = 11/60$) to every amplitude threshold $\theta \in \mathbb{R}$ with bad-numerator cutoff $\beta(\theta) = 101/60 - 2\theta$.
   - `non_spike_energy_eventually`, `spike_reduction_to_frozen`, `sparse_bad_34_of_task62`, `spike_rms_excess`, `spike_bad_count_le`: Reduces the frozen target cleanly to `spikeBand N a`, where every modulus exceeds its own modulus RMS squared by $> \frac{1}{4}N^{5/12}$ and admits at most $N^{1/12}$ competing large numerators.
2. **Localized fourth-moment spike dispersion**:
   - `fourth_moment_identity`, `spike_fourth_moment_lower`, `localized_prime_spike_energy_le`, `high_amplitude_spike_dispersion_bound`, `localized_spike_dispersion_suffices`: Proves $\frac{1}{4}|S_p(N, b/q)|^4 \le \sum_{\chi \in \mathrm{evenNonprincipal}(q)} |\mathrm{primeDifferences}(N, q, \chi^{-1})|^2$ for $N \ge 512$ on every prime spike modulus, strictly strengthening the global dispersion reduction by restricting the sum to `primeSpikeBand N a` (and relaxing the required exponent above amplitude $N^{3/4}$ from $10/3$ to $41/12$).
3. **Odd-gap elimination & middle-window even-gap variance**:
   - `odd_gapWeight_le`, `odd_gap_dispersion_bound`: Proves all odd prime gaps arise solely from $(2, 2 + h)$ with weight $\le \log 2 \cdot \log N$, bounding all odd-gap dispersion by $4(\pi+1)(\log 2)^2 N^2 (\log N)^2$ (saving $N^{4/3}$ below $N^{10/3}$).
   - `general_char_variance_identity`, `dispersion_le_even_mid_variance`: Generalizes `far_class_identity` to arbitrary real gap weights and reduces global dispersion to purely even gaps in $(H, N - L]$ ($H \le N^{1/3}$, $L \le N^{7/9}$).
4. **Full `GapResidueKernel` wiring, even-ramp subtraction, & short-window collision vanishing**:
   - `intervalModel_two_eq_evenRamp`, `evenRamp_variance_band_bound`, `evenRamp_total_mass_lower`, `evenGapWeight_total_mass_le`, `even_ramp_scale_le`, `dispersion_le_normalized_even_cross`, `evenMidRamp_variance_band_bound`, `evenMidRamp_total_mass_lower`, `dispersion_le_middle_normalized_cross`: Identifies `intervalModel (N/2) 2 q χ` with the even triangular ramp character sum, bounds its weighted band variance by $N^3$ (and $O(N^{10/3})$ with zero logs for the truncated middle ramp), proves uniform $O(1)$ mass-matching scale, and wires dispersion end-to-end to the zero-total even residual cross decomposition.
   - `window_same_sign_cross_vanishing`, `short_even_both_cross_vanishing`, `short_even_band_dispersion_sharp`: Proves unconditional off-diagonal collision vanishing on windows of width $< 2q$ and gaps $< q$, giving a Large-Sieve-free sharp constant-$2$ dispersion bound for even gaps $< \sqrt{N}/2$.
5. **Short-divisor wiring & $L^2$ sharpness**:
   - `short_divisor_reduction_to_frozen` (wires `Task17c98b0d6f0fe45a4673b5ae` directly into the frozen statement) and `general_sequence_large_sieve_sharpness` (formal unit-modulus witness attaining $\mathrm{energy}\,N\,a\,c \ge N^2$ at any band modulus).

---

## 3. Quantitative Barrier Summary (Why $N^{23/12+\eta}$ Remains Open)

Every standard unconditional harmonic-analysis route hits the exact $N^2$ wall (saving $0$ over the additive large sieve instead of $N^{1/12}$):

1. **Pointwise RMS barrier**: Across $|\mathrm{band}\,N| \asymp \sqrt{N}/\log N$ primes, $N^{23/12}$ requires an RMS amplitude of $N^{17/24} \approx N^{0.7083} < N^{3/4}$. Even pointwise GRH ($N^{3/4}\log^2 N$) gives $N^2 (\log N)^{O(1)}$ upon summing over the band (and yields only $N^{7/2}$ in `dispersion_le_sup` vs. the required $N^{10/3}$).
2. **Polignac/Goldbach variance barrier for gap models**: Even after subtracting a truncated singular-series model $M(N, h)$ up to $D = N^{1/3}$ (whose own dispersion is $\ll N^{19/6}\log^2 N$), obtaining $\mathrm{dispersion}(N) \ll N^{10/3}$ via the multiplicative large sieve requires $\sum_{h < N} |g_{\mathrm{even}}(N, h) - M(N, h)|^2 \ll N^{7/3}$, which would imply a Polignac exceptional-set bound $E_{\mathrm{Polignac}}(N) \ll N^{1/3+\varepsilon}$ (stronger than even the GRH bound $N^{1/2}\log^3 N$).
3. **Bilinear Type II & Type III saturation at $N^2$**:
   - Dual Cauchy–Schwarz in $m$ + additive large sieve over $(q, n)$ is sharp at $N^2/\log N$ (saturated by choosing $a(q) \equiv m_0^{-1} \pmod q$ with $m_0 \approx \sqrt{N}$, which concentrates $|F(j m_0)| \asymp \sqrt{|\mathcal{Q}|} K$ on sparse multiples $j m_0$). Bypassing this requires a genuine $L^1$ estimate on $F(m)$ rather than $L^2$ Cauchy–Schwarz.
   - Multiplicative character Cauchy–Schwarz already produces $N^2/\log N$ on the diagonal $m_1 = m_2$ alone.
   - In `doublePrimeTail N`, the single $k = 2$ slice is $S_{\mathrm{prime}}(N/2, 2 a(q)/q)$ minus a short tail, so fiber-by-fiber bounds cannot beat $N^2$.
   - Type III trilinear splitting ($M_1 = M_2 = M_3 = N^{1/3}$) requires beating $\sqrt{q M_2 M_3} = q^{7/6}$ pointwise on $q^{2/3}\times q^{2/3}$ bilinear sums, which is saturated by quadratic-phase sequences $e(x^2/(2q))$.
4. **Archimedean stationary-phase obstruction**: The completely multiplicative sequence $f(m) = m^{-2\pi i \sqrt{N}}$ (and its non-negative cosine/Type-II variants) with fixed numerator $a_q = 1$ has a stationary point $r_0 = q\sqrt{N} \in [0.6N, 0.9N]$, giving $|S_f(N, 1/q)| \asymp N^{3/4}$ across $[0.6\sqrt{N}, 0.9\sqrt{N}]$ and $\sum |S_f(N, 1/q)|^2 \asymp N^2/\log N \gg N^{23/12}$ while simultaneously preserving $\|f\|_2^2 \asymp N$, $D_f(N, q) \asymp N^{3/2}$, sparse bad numerators $B_{3/4}(N, q) = O(1)$, and $\mathrm{dispersion}_f \asymp N^{7/2}/\log N$. Any complete proof of $N^{23/12+\eta}$ must therefore rule out archimedean and twisted pretentiousness at height $|t| \asymp \sqrt{N}$ using specific arithmetic structure of $\Lambda$ and $\mu$.
