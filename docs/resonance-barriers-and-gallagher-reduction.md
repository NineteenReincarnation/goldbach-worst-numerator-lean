# Formalized Barriers, Rational Resonance, Linear Character Cuts, and Well-Spaced Dilated-Prime Reductions

This note documents the second wave of verified, sorry-free Lean 4.36.0 theorems for `L-goldbach-worst-numerator-quadratic-mean`, formalized in [ResonanceAndBarrier.lean](../lean/Conjectures/Goldbach/ResonanceAndBarrier.lean) (36 public theorems; 340 theorem declarations) and [GallagherWellSpacedReduction.lean](../lean/Conjectures/Goldbach/GallagherWellSpacedReduction.lean) (35 public theorems + 9 public lemmas; 283 theorem declarations), extending [VaughanBandTailReduction.lean](../lean/Conjectures/Goldbach/VaughanBandTailReduction.lean) and [DispersionSpikeReduction.lean](../lean/Conjectures/Goldbach/DispersionSpikeReduction.lean).

All theorems compile cleanly via standalone `cd lean && lake build` under Lean 4.36.0 and the pinned Mathlib commit (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and every declaration depends strictly on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. Machine-Checked Quantitative Barriers (`ResonanceAndBarrier.lean` & `GallagherWellSpacedReduction.lean`)

Rather than relying on heuristic barrier arguments, we formalize four quantitative obstructions directly in Lean 4:

1. **Archimedean & Nonnegative Pretentiousness Barriers** (`ResonanceAndBarrier.lean`, Pillar 1 — 13 theorems):
   - Proves the Chebyshev/Bertrand band lower bound `band_card_lower` ($|\mathrm{band}(N)| \ge \sqrt{N}/(4\log N)$) and sharp Kuzmin–Landau exponential-sum bounds (`kuzmin_landau_increasing`, `kuzmin_landau_decreasing`, `kuzmin_landau_neg_increasing`).
   - Proves that the completely multiplicative unit-modulus twist $f_N(m) = m^{-2\pi i (3/4)\sqrt{N}}$ attains $\|S(N, f_N, 1/q)\| \ge \frac{1}{20} N^{3/4}$ uniformly for every $q \in \mathrm{band}(N)$ (`archimedean_pointwise_lower`) and quadratic mean $\ge \frac{1}{1600} N^2 / \log N$ even at fixed numerator $a(q) \equiv 1$ (`archimedean_quadratic_mean_barrier`), formally refuting any uniform sub-quadratic exponent $\theta < 2$ (`archimedean_refutes_generic_subquadratic`).
   - `archimedean_sparse_spike_barrier` proves the barrier **survives all `DispersionSpikeReduction` filters** (energy $\ge \frac{1}{3200} N^2/\log N$ on a majority subset of moduli with low denominator energy, $O(\log N)$ bad numerators, and genuine $N^{5/12}$ RMS excess).
   - `nonneg_cosine_archimedean_barrier` upgrades this to the **nonnegative** bounded sequence $g_N(m) = 1 + \cos(2\pi \cdot \frac{3}{4}\sqrt{N}\log m) \in [0, 2]$, attaining quadratic mean $\ge \frac{1}{10000} N^2 / \log N$ at $a(q) \equiv 1$.
2. **Bilinear Sparse-Multiple & Quadratic-Phase Flat-Spectrum Barriers** (`ResonanceAndBarrier.lean`, Pillar 2 — 4 theorems):
   - `bilinear_sparse_multiple_barrier`: Using the reduced modular-inverse selector $a(q) = m_0^{-1} \bmod q$, proves that for **every** bilinear box $(M, K)$ with $32\sqrt{N} \le M$, $1 \le K$, $MK \le N$ (including $M = N^{2/3}, K = N^{1/3}$ and the `doublePrimeTail` box $M = N^{17/24}, K = N^{7/24}$), there exist nonnegative sequences of exact $L^2$ masses $M$ and $K$ attaining bilinear quadratic mean $\ge (MK)^2 / (1024 \log N)$.
   - `quadratic_phase_flat_spectrum`: Proves the exact flat-spectrum Gauss-chirp identity $\bigl\|\sum_{v \in \mathbb{Z}/q\mathbb{Z}} e((c v^2 + u v)/q)\bigr\|^2 = q$ for every odd prime $q$, $c \neq 0$, and frequency $u$.
3. **Phase-Destroying Character-Triangle Barrier — even under GRH** (`GallagherWellSpacedReduction.lean`, Direction B):
   - `phase_destroying_char_l1_lower` and `phase_preserving_char_cauchy_schwarz_ceiling` prove that whenever $\|S(N, \chi)\| \le M$ for all $\chi \neq 1 \bmod q$,
     $$\frac{\sqrt{q}}{\varphi(q)} \sum_{\chi \neq 1} \|S(N, \chi)\| \ge \frac{D_p(N, q) - \varphi(q)\|c_0(N, q)\|^2}{\sqrt{q}\,M}.$$
     Even under full GRH ($M \ll N^{1/2}\log^2 N$), taking absolute values inside the character sum forces $\gg N^{3/4}/\log^2 N$ pointwise and $\gg N^2/\log^5 N$ in quadratic mean. Any character-based proof must retain the Gauss-sum and numerator phases $\tau(\chi^{-1})\chi(a_q)$.
4. **Short-Interval Variance & Quasi-RH Coupling even at $a(q) \equiv 1$** (`GallagherWellSpacedReduction.lean`, Direction A):
   - `one_over_q_reduced_to_short_interval_variance` links $\sum_{q \in \mathrm{band}(N)} |S(N, 1/q)|^2$ directly to centered short-interval prime variance at scale $H = \lfloor \sqrt{N}/6 \rfloor$ via our self-contained discrete Gallagher lemma (`discrete_gallagher_integral_le`) and Ramanujan main-term subtraction (`ramanujan_main_term_band_energy_le`). Hypothetical off-line zeta zeros $\rho_k = \beta_k + i\gamma_k$ with $\gamma_k \asymp 2\pi\sqrt{N_k}$ and $\beta_k \in (23/24, 1)$ remain strictly below both Vinogradov's $N^{4/5}$ and Maynard–Pandey–Radziwiłł's $N^{19/24+o(1)}$ (`arXiv:2608.14777`) pointwise while exceeding $N^{23/12}$ in quadratic mean.

---

## 2. New Unconditional Cuts & Lossless Reductions

### A. Phase-Preserving Linear Character Cut ($N^{19/30}$) & Polylog Diagonal (`ResonanceAndBarrier.lean`, Pillar 4 — 8 theorems)
- `expSum_eq_gauss_char_decomp`, `denominatorEnergy_eq_principal_add_nonprincipal_chars`, `linearCharPiece_norm_sq_le`, `linear_sparse_char_elimination`, `largePrimeChars_card_le`, `phase_preserving_character_reduction_iff`:
  On `lowEnergyPrimeBand N` ($D_p(N, q) < N^{101/60}$), per-modulus character Parseval forces at most $N^{5/12}$ nonprincipal characters to satisfy $\|T_p(N, q, \chi)\| > N^{19/30}$. Linear Gauss-sum duality unconditionally eliminates all such large characters with explicit bound $4(\pi+1)(\log 4 + 4) N^{23/12}\log N$, giving a **lossless $\iff$ equivalence** restricting the frozen target to small-amplitude characters $\|T_p(N, q, \chi)\| \le N^{19/30}$ over `lowBand N ∩ lowEnergyPrimeBand N`.
- `divisor_sq_sum_le`, `centered_residue_diagonal_polylog`:
  Proves $\sum_{m=1}^Y d(m)^2 \le Y(1 + \log\max(1, Y))^3$ and upgrades the band-summed centered-residue Möbius-log diagonal to explicit $2(\pi+1) N^{3/2}(\log N)^2 (1 + \log N)^3$ uniformly for every cutoff $U$ with zero $N^\varepsilon$ loss.

### B. Cross-Modulus Rational Resonance, Discrete Gallagher, & Dirichlet Major–Minor Split (`ResonanceAndBarrier.lean` Pillar 3 & `GallagherWellSpacedReduction.lean` Direction A — 24 theorems)
- Exact mod-1 separation $1/N$ (`band_distinct_separation`, `band_fraction_sep`), Farey repulsion $1/(r\sqrt{N})$ (`band_rational_repulsion`, `band_rational_cluster_gap`, `band_disjoint_from_major_arcs`, `small_denom_cluster_empty_of_tiny_radius`), cluster packing $\le 2\Delta N + 1$ (`band_cluster_packing`, `arcBand_card_le`), and unconditional elimination of sparse clusters and narrow arcs $\Delta \le N^{-41/60}$ (`sparse_band_subset_energy_eventually`, `sparse_cluster_union_elimination`, `narrow_arc_energy_eventually`).
- Self-contained pigeonhole Dirichlet approximation (`dirichlet_approx`), lossless major–minor and Farey resonance splits (`lowBand_resonance_split_iff`, `lowBand_sparse_resonance_elim_iff`, `band_energy_major_minor_split`), and discrete Gallagher cluster-to-short-interval transfer (`discrete_gallagher_integral_le`, `arc_cluster_energy_le_short_interval_variance`, `major_cluster_reduced_to_centered_variance`).

### C. Bilinear Character/$L^1$ Duality & Well-Spaced Dyadic `doublePrimeTail` Elimination (`GallagherWellSpacedReduction.lean`, Directions B & C — 22 theorems)
- Exact factored Gauss-sum character equivalence (`doublePrimeTail_eq_gauss_char_expansion`, `doublePrimeTail_char_reduction_iff`) and prime-$L^1$ duality criterion (`doublePrimeTail_l1_duality_bound`, `doublePrimeTail_l1_criterion_suffices`: proving prime-$L^1$ dual norm $\le N^{11/12+\delta}$ implies the full conjecture).
- Cutoff-free dilated prime equivalence (`dilatedPrimeSum_reduction_iff`), optimal cube-root cancellation at $N^{11/6+\delta}$ (`parametric_dilated_prime_cancellation`, `cube_root_dilated_prime_energy_eventually`, saving a full $N^{1/12}$ below $N^{23/12}$), and middle-$k$ band cancellation $N^{7/24} < k \le N^{5/12}$ (`middle_dilated_band_cancellation`).
- Self-contained arbitrary-spacing analytic large sieve (`well_spaced_large_sieve`) and discrete Fourier cutoff separation (`indicator_le_eq_discrete_fourier`), proving **`dyadic_well_spaced_breaks_target_eventually`**: every dyadic slice $M \in [N^{1/12}, N]$ of `doublePrimeTail N` whose dilated frequencies $\{a_q k / q \bmod 1\}$ are $N^{-11/12}$-well-spaced unconditionally beats $N^{23/12+\eta}$ (with an $N^{1/8}$ margin over generic spacing $N^{-19/24}$). Thus the entire mid-to-large-$k$ obstacle collapses onto the cross-modulus resonance set $\|a_{q_1}k_1/q_1 - a_{q_2}k_2/q_2\|_{\mathbb{R}/\mathbb{Z}} < N^{-11/12}$ together with the small-$k$ range $2 \le k \le N^{1/12}$.
