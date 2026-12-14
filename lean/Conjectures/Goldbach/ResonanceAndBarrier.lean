import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.WorstNumeratorQuadraticMean
import Conjectures.Goldbach.VaughanBandTailReduction
import Conjectures.Goldbach.DispersionSpikeReduction
import Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b
import Conjectures.Cuts.Task62d5ff312e34770dc228a989

/-!
# Resonance Reductions, Phase-Preserving Character Bridges, and Quantitative Barriers

This module establishes genuinely new unconditional results for
`L-goldbach-worst-numerator-quadratic-mean` beyond `VaughanBandTailReduction.lean`
and `DispersionSpikeReduction.lean`:

1. **Pillar 1 (Archimedean Pretentiousness and Nonnegative Stationary-Phase Barriers)**:
   Formalizes the Chebyshev/Bertrand lower bound `|band N| >= sqrt N / (4 log N)`,
   proves the Kuzmin-Landau first-derivative exponential-sum inequality with sharp
   cotangent constant `1 / (pi * theta) + 2`, and proves that the completely
   multiplicative unit-modulus sequence `f_N(m) = m^(-2 pi i (3/4) sqrt N)` — as well
   as its real nonnegative cosine variant `g_N(m) = 1 + cos(2 pi (3/4) sqrt N log m)` —
   attains `|S(N, 1/q)| >> N^(3/4)` uniformly for every `q in band N`, yielding
   quadratic mean `>> N^2 / log N` even at fixed numerator `a(q) = 1` and even after
   restricting to sparse-bad-numerator spike moduli.
2. **Pillar 2 (Bilinear Sparse-Multiple and Quadratic-Phase Barriers)**:
   Formalizes the adversarial modular-inverse witness `a(q) = m0^(-1) mod q`
   showing that generic L^2 bilinear Type II bounds cannot beat `(M K)^2 / (16 log N)`
   for any `M >= 2 sqrt N`, together with the discrete Gauss-chirp flat-spectrum
   witness attaining exact modulus `sqrt q` at every frequency modulo an odd prime `q`.
3. **Pillar 3 (Cross-Modulus Rational Resonance and Major-Arc Cluster Separation)**:
   Proves unconditional Farey repulsion of `band N` from all standard major arcs
   (`r < sqrt N / 2`, `W < sqrt N`), pairwise disjointness of small-denominator
   rational clusters, `1/N`-separation cluster packing bounds, unconditional
   elimination of sparse resonant clusters via `Task4251c7d2ab587801b0b6fa1b`, and a
   lossless equivalence splitting `lowBand N` into resonant clusters and
   minor-arc-repelled moduli.
4. **Pillar 4 (Phase-Preserving Linear Gauss-Sum Character Bridge and Polylog Diagonal)**:
   Proves the exact linear (non-squared) Gauss-sum character identity for `expSum`,
   the exact per-modulus Parseval identity linking `denominatorEnergy` to character
   twist sums, sparse-character elimination up to `N^(5/12)` characters per modulus,
   unconditional elimination of all characters with `|T_p(N, q, chi)| > N^(19/30)` on
   low-energy moduli, a lossless equivalence for the frozen target, and an explicit
   polylogarithmic centered-residue diagonal bound `O(N^(3/2) log^5 N)` upgrading
   `N^(3/2 + eps)`.
-/

namespace GoldbachResonanceAndBarrier

open Finset Filter
open GoldbachWorstNumerator
open scoped BigOperators ComplexConjugate

/-! ## Section 1: Elementary Band Prime Count Lower Bound -/

private theorem centralBinom_le_band_factor (N : ℕ) (hN : 36 ≤ N) :
    let n := N.sqrt / 2
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (band N).card := by
  intro n
  have hn_ge3 : 3 ≤ n := by
    have h6 : 6 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [n]
    omega
  have hn_pos : 0 < n := by omega
  have hn2_pos : 1 ≤ 2 * n := by omega
  have h2n_le_sqrt : 2 * n ≤ N.sqrt := by
    dsimp [n]
    omega
  have hsqrt_le : N.sqrt ≤ 2 * n + 1 := by
    dsimp [n]
    omega
  let f (x : ℕ) : ℕ := x ^ n.centralBinom.factorization x
  let S := (range (2 * n + 1)).filter Nat.Prime
  let S1 := S.filter (fun p => p ≤ 2 * n / 3)
  let S2 := S.filter (fun p => n < p)
  have hprod_S : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne (fun p _ hp => ?_)
    contrapose hp
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
  have hprod_split : (∏ p ∈ S, f p) = (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hsub : S1 ∪ S2 ⊆ S := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
    rw [← Finset.prod_union hdisj]
    symm
    refine Finset.prod_subset hsub (fun p hp hnot => ?_)
    have hpPrime : p.Prime := (mem_filter.mp hp).2
    have hnot1 : ¬ p ≤ 2 * n / 3 := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hp, h⟩))
    have hnot2 : ¬ n < p := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hp, h⟩))
    have hlt3 : 2 * n < 3 * p := by omega
    have hple : p ≤ n := by omega
    dsimp only [f]
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hple hlt3, pow_zero]
  have hS1_bound : (∏ p ∈ S1, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (mul_pos two_pos hn_pos)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right hn2_pos ?_
      have hsub : S1.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        obtain ⟨hp1, hps⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hp1).1).2.one_lt.le, hps⟩
      calc (S1.filter (· ≤ Nat.sqrt (2 * n))).card
          ≤ (Icc 1 (Nat.sqrt (2 * n))).card := card_le_card hsub
        _ = Nat.sqrt (2 * n) := by rw [Nat.card_Icc]; omega
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      calc ∏ p ∈ S1.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p
          ≤ ∏ p ∈ S1.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), p := by
            refine Finset.prod_le_prod fun p hp => ?_
            obtain ⟨hp1, hpgt⟩ := mem_filter.mp hp
            have hpPrime : p.Prime := (mem_filter.mp (mem_filter.mp hp1).1).2
            have hle1 : n.centralBinom.factorization p ≤ 1 :=
              Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hpgt))
            exact (Nat.pow_le_pow_right hpPrime.one_lt.le hle1).trans (pow_one p).le
        _ ≤ primorial (2 * n / 3) := by
            refine Finset.prod_le_prod_of_subset_of_one_le ?_ (fun p hp _ => ?_)
            · intro p hp
              obtain ⟨hp1, _⟩ := mem_filter.mp hp
              obtain ⟨hpS, hple⟩ := mem_filter.mp hp1
              exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hpS).2⟩
            · exact (mem_filter.mp hp).2.one_lt.le
  have hS2_sub_band : S2 ⊆ band N := by
    intro p hp
    obtain ⟨hpS, hpgt⟩ := mem_filter.mp hp
    obtain ⟨hpR, hpPrime⟩ := mem_filter.mp hpS
    have hple : p ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hpR)
    have hN_lt : N < (N.sqrt + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt N
    have h4p : N ≤ 4 * p ^ 2 := by
      have h1 : N.sqrt + 1 ≤ 2 * p := by omega
      have h2 : (N.sqrt + 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : (2 * p) ^ 2 = 4 * p ^ 2 := by ring
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpPrime.two_le, hple.trans h2n_le_sqrt⟩, hpPrime, h4p⟩
  have hS2_bound : (∏ p ∈ S2, f p) ≤ (2 * n) ^ (band N).card := by
    have hsqrt_lt_n : Nat.sqrt (2 * n) < n := by
      rw [Nat.sqrt_lt']
      nlinarith
    calc ∏ p ∈ S2, f p
        ≤ ∏ _p ∈ S2, (2 * n) := by
          refine Finset.prod_le_prod fun p hp => ?_
          obtain ⟨hpS, hpgt⟩ := mem_filter.mp hp
          obtain ⟨hpR, hpPrime⟩ := mem_filter.mp hpS
          have hple : p ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hpR)
          have hle1 : n.centralBinom.factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_trans hsqrt_lt_n hpgt))
          exact (Nat.pow_le_pow_right hpPrime.one_lt.le hle1).trans ((pow_one p).le.trans hple)
      _ = (2 * n) ^ S2.card := Finset.prod_const _
      _ ≤ (2 * n) ^ (band N).card := Nat.pow_le_pow_right hn2_pos (card_le_card hS2_sub_band)
  rw [hprod_S, hprod_split]
  exact Nat.mul_le_mul hS1_bound hS2_bound

/-- Chebyshev/Bertrand lower bound on the number of primes in `band N`:
eventually `|band N| >= sqrt N / (4 log N)`. -/
theorem band_card_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ ((band N).card : ℝ) := by
  have hsqrt_tend : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog_small : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < 1 / 100 by norm_num)
    filter_upwards [hsqrt_tend.eventually h, eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hN0 : (0 : ℝ) ≤ N := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0 _)] using hN
  have hN_large : ∀ᶠ N : ℕ in atTop,
      (36 : ℕ) ≤ N ∧ 512 ≤ N.sqrt / 2 ∧ (1000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2000000 : ℕ)] with N hN
    have hsq : 1414 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    refine ⟨by omega, by omega, ?_⟩
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1000 ^ 2 ≤ N by omega))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlog_small.and hN_large)
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨hlogN, hN36, hn512, hsqrt1000⟩ := hN₀ N hN
  let n : ℕ := N.sqrt / 2
  have hn_pos : 0 < n := by omega
  have h2n_pos : 0 < 2 * n := by omega
  have hN_pos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hfour : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hcb := centralBinom_le_band_factor N hN36
  have hmul : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (band N).card) :=
    lt_of_lt_of_le hfour (Nat.mul_le_mul_left n hcb)
  have hmulR : (4 : ℝ) ^ n < (n : ℝ) * (((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
      (4 : ℝ) ^ (2 * n / 3) * ((2 * n : ℕ) : ℝ) ^ (band N).card) := by
    exact_mod_cast hmul
  have hlog_ineq := Real.log_lt_log (by positivity) hmulR
  have h2nR_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2n_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_lhs : Real.log ((4 : ℝ) ^ n) = (n : ℝ) * Real.log 4 := by
    rw [Real.log_pow]
  have hlog_rhs :
      Real.log ((n : ℝ) * (((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
        (4 : ℝ) ^ (2 * n / 3) * ((2 * n : ℕ) : ℝ) ^ (band N).card)) =
      Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) +
        ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 +
        ((band N).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    rw [Real.log_mul hnR_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hdiv3 : ((2 * n / 3 : ℕ) : ℝ) ≤ (2 : ℝ) * (n : ℝ) / 3 := by
    have hnat : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have hR : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog4_ge : (13 / 10 : ℝ) ≤ Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith [Real.log_two_gt_d9, h4]
  have h2n_le_sqrtN : ((2 * n : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (2 * n : ℕ) ≤ N.sqrt := by dsimp [n]; omega
    exact (show ((2 * n : ℕ) : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast h1).trans
      Real.nat_sqrt_le_real_sqrt
  have hlog2n_le : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log (N : ℝ) / 2 := by
    calc Real.log ((2 * n : ℕ) : ℝ)
        ≤ Real.log (Real.sqrt (N : ℝ)) := Real.log_le_log h2nR_pos h2n_le_sqrtN
      _ = Real.log (N : ℝ) / 2 := Real.log_sqrt hN_pos.le
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) / 2 :=
    (Real.log_le_log hnR_pos (by push_cast; linarith : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ))).trans hlog2n_le
  have hsqrt2n_le : (Nat.sqrt (2 * n) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc (Nat.sqrt (2 * n) : ℝ)
        ≤ Real.sqrt ((2 * n : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt h2n_le_sqrtN
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
          norm_num
  have hn_lower : (49 / 100 : ℝ) * Real.sqrt (N : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) - 1 < (N.sqrt : ℝ) := by
      have hlt : N < (N.sqrt + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
      have hltR : (N : ℝ) < ((N.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hs : Real.sqrt (N : ℝ) < (N.sqrt : ℝ) + 1 :=
        Real.sqrt_lt' (by positivity) |>.mpr hltR
      linarith
    have h2 : (N.sqrt : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have : N.sqrt ≤ 2 * n + 1 := by dsimp [n]; omega
      exact_mod_cast this
    linarith
  have hN14_sq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
    norm_num
  have herr1 : (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
      (1 / 200 : ℝ) * Real.sqrt (N : ℝ) := by
    have hlog2n_pos : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
    calc (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ) / 2) :=
          mul_le_mul hsqrt2n_le hlog2n_le hlog2n_pos (Real.rpow_nonneg hN_pos.le _)
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (((1 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 2) := by
          gcongr
      _ = (1 / 200 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (1 / 200 : ℝ) * Real.sqrt (N : ℝ) := by rw [hN14_sq]
  have herr2 : Real.log (n : ℝ) ≤ (1 / 200 : ℝ) * Real.sqrt (N : ℝ) := by
    have hN14_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
    linarith
  have hmain : (1 / 8 : ℝ) * Real.sqrt (N : ℝ) ≤
      ((band N).card : ℝ) * (Real.log (N : ℝ) / 2) := by
    have hlog4_pos : 0 < Real.log 4 := by linarith
    have h1 : (n : ℝ) / 3 * Real.log 4 ≤
        (n : ℝ) * Real.log 4 - ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hdiv3 hlog4_pos.le]
    have h2 : ((band N).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
        ((band N).card : ℝ) * (Real.log (N : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hlog2n_le (Nat.cast_nonneg _)
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (N : ℝ))]
  linarith

/-! ## Section 2: Sharp Kuzmin-Landau First-Derivative Exponential-Sum Bound -/

private noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_ePhase (x : ℝ) : star (ePhase x) = ePhase (-x) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma cot_coeff_mul_diff {d : ℝ} (hsin : Real.sin (Real.pi * d) ≠ 0) :
    ((-(1 / 2 : ℝ) : ℂ) - ((Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d)) : ℝ) : ℂ) *
      Complex.I) * (ePhase d - 1) = 1 := by
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * d)
  have hre : (ePhase d - 1).re = -2 * Real.sin (Real.pi * d) ^ 2 := by
    unfold ePhase
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul']
    nlinarith
  have him : (ePhase d - 1).im = 2 * Real.sin (Real.pi * d) * Real.cos (Real.pi * d) := by
    unfold ePhase
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
      show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.sin_two_mul]
    ring
  let z : ℂ := ePhase d - 1
  let c : ℝ := Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d))
  change (((-(1 / 2 : ℝ) : ℝ) : ℂ) - (c : ℂ) * Complex.I) * z = 1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    dsimp only [z]
    rw [hre, him]
    dsimp only [c]
    field_simp [hsin]
    nlinarith
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    dsimp only [z]
    rw [hre, him]
    dsimp only [c]
    field_simp [hsin]
    ring

private lemma sin_ge_mul_cos_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let g (t : ℝ) : ℝ := Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt g (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have hsub : HasDerivAt g (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t := h1.sub h2
    have hval : Real.cos t - (1 * Real.cos t + t * (-Real.sin t)) = t * Real.sin t := by ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
      rw [(hderiv t hts).deriv]
      exact mul_nonneg hts.1 (Real.sin_nonneg_of_nonneg_of_le_pi hts.1 (by linarith [hts.2, Real.pi_pos]))
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, Real.sin_zero, zero_mul, sub_self] at h0
  linarith

private lemma cos_div_sin_le_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x / Real.sin x ≤ 1 / x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsin hx0, one_mul]
  simpa [mul_comm] using sin_ge_mul_cos_of_mem_Icc hx0.le hx1

private lemma cos_div_sin_anti {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ Real.pi / 2) :
    Real.cos y / Real.sin y ≤ Real.cos x / Real.sin x := by
  have hxsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hysin : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (hx0.trans_le hxy) (by linarith [Real.pi_pos])
  have hcos : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_pos]) hxy
  have hsin : Real.sin x ≤ Real.sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy1 hxy
  have hcosy : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy1⟩
  rw [div_le_div_iff₀ hysin hxsin]
  exact mul_le_mul hcos hsin hxsin.le (hcosy.trans hcos)

private lemma abel_sum_diff (a z : ℕ → ℂ) (A : ℕ) :
    ∀ L : ℕ, (∑ j ∈ range (L + 1), a (A + j) * (z (A + j + 1) - z (A + j))) =
      a (A + L) * z (A + L + 1) - a A * z A -
        ∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1) := by
  intro L
  induction L with
  | zero =>
    simp
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : A + (k + 1) = A + k + 1 := by omega
    rw [h1]
    ring

/-- Sharp Kuzmin-Landau first-derivative exponential-sum bound for monotone
nondecreasing phase steps in `[theta, 1/2]`. -/
theorem kuzmin_landau_increasing (φ : ℕ → ℝ) (A B : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hstep_lo : ∀ m, A ≤ m → m < B → θ ≤ φ (m + 1) - φ m)
    (hstep_hi : ∀ m, A ≤ m → m < B → φ (m + 1) - φ m ≤ 1 / 2)
    (hmono : ∀ m, A ≤ m → m + 1 < B → φ (m + 1) - φ m ≤ φ (m + 2) - φ (m + 1)) :
    ‖∑ m ∈ Icc A B, ePhase (φ m)‖ ≤ 1 / (Real.pi * θ) + 2 := by
  by_cases hAB : B ≤ A
  · by_cases heq : B = A
    · subst heq
      simp only [Icc_self, sum_singleton, norm_ePhase]
      have hpos : 0 ≤ 1 / (Real.pi * θ) := by positivity
      linarith
    · have hempty : Icc A B = ∅ := Icc_eq_empty (by omega)
      rw [hempty, sum_empty, norm_zero]
      positivity
  push Not at hAB
  set L : ℕ := B - A - 1 with hL_def
  have hB_eq : A + L + 1 = B := by omega
  have hsplit : (∑ m ∈ Icc A B, ePhase (φ m)) =
      (∑ j ∈ range (L + 1), ePhase (φ (A + j))) + ePhase (φ B) := by
    have hIcc : Icc A B = insert B (Ico A B) := by
      ext m
      simp only [mem_Icc, mem_insert, mem_Ico]
      omega
    have hnot : B ∉ Ico A B := by simp
    rw [hIcc, sum_insert hnot, add_comm]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    have hBA : B - A = L + 1 := by omega
    rw [hBA]
  let c (m : ℕ) : ℝ :=
    Real.cos (Real.pi * (φ (m + 1) - φ m)) / Real.sin (Real.pi * (φ (m + 1) - φ m))
  let a (m : ℕ) : ℂ :=
    (-(1 / 2 : ℝ) : ℂ) - ((c m / 2 : ℝ) : ℂ) * Complex.I
  let z (m : ℕ) : ℂ := ePhase (φ m)
  have hc_nonneg (m : ℕ) (hmA : A ≤ m) (hmB : m < B) : 0 ≤ c m := by
    have hd0 : 0 < Real.pi * (φ (m + 1) - φ m) :=
      mul_pos Real.pi_pos (lt_of_lt_of_le hθ (hstep_lo m hmA hmB))
    have hd1 : Real.pi * (φ (m + 1) - φ m) ≤ Real.pi / 2 := by
      linarith [mul_le_mul_of_nonneg_left (hstep_hi m hmA hmB) Real.pi_pos.le]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hd1⟩)
      (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])).le
  have hc_anti (m : ℕ) (hmA : A ≤ m) (hmB : m + 1 < B) : c (m + 1) ≤ c m := by
    have hd0 : 0 < Real.pi * (φ (m + 1) - φ m) :=
      mul_pos Real.pi_pos (lt_of_lt_of_le hθ (hstep_lo m hmA (by omega)))
    have hdle : Real.pi * (φ (m + 1) - φ m) ≤ Real.pi * (φ (m + 2) - φ (m + 1)) :=
      mul_le_mul_of_nonneg_left (hmono m hmA hmB) Real.pi_pos.le
    have hd1 : Real.pi * (φ (m + 2) - φ (m + 1)) ≤ Real.pi / 2 := by
      linarith [mul_le_mul_of_nonneg_left (hstep_hi (m + 1) (by omega) hmB) Real.pi_pos.le]
    exact cos_div_sin_anti hd0 hdle hd1
  have hterm (j : ℕ) (hj : j ∈ range (L + 1)) :
      ePhase (φ (A + j)) = a (A + j) * (z (A + j + 1) - z (A + j)) := by
    have hlt : A + j < B := by have := mem_range.mp hj; omega
    have hd0 : 0 < Real.pi * (φ (A + j + 1) - φ (A + j)) :=
      mul_pos Real.pi_pos (lt_of_lt_of_le hθ (hstep_lo (A + j) (by omega) hlt))
    have hd1 : Real.pi * (φ (A + j + 1) - φ (A + j)) ≤ Real.pi / 2 := by
      linarith [mul_le_mul_of_nonneg_left (hstep_hi (A + j) (by omega) hlt) Real.pi_pos.le]
    have hsin : Real.sin (Real.pi * (φ (A + j + 1) - φ (A + j))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])).ne'
    have hfac : z (A + j + 1) - z (A + j) =
        ePhase (φ (A + j)) * (ePhase (φ (A + j + 1) - φ (A + j)) - 1) := by
      dsimp only [z]
      rw [mul_sub, mul_one, ← ePhase_add, add_sub_cancel]
    have haeq : a (A + j) = (-(1 / 2 : ℝ) : ℂ) -
        ((Real.cos (Real.pi * (φ (A + j + 1) - φ (A + j))) /
          (2 * Real.sin (Real.pi * (φ (A + j + 1) - φ (A + j)))) : ℝ) : ℂ) * Complex.I := by
      dsimp only [a, c]
      congr 2
      ring
    rw [hfac, ← mul_assoc, mul_comm (a (A + j)), mul_assoc, haeq, cot_coeff_mul_diff hsin, mul_one]
  have hsum_eq : (∑ j ∈ range (L + 1), ePhase (φ (A + j))) =
      a (A + L) * z (A + L + 1) - a A * z A -
        ∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1) := by
    rw [sum_congr rfl hterm, abel_sum_diff]
  have hnorm_a (m : ℕ) (hmA : A ≤ m) (hmB : m < B) : ‖a m‖ ≤ 1 / 2 + c m / 2 := by
    dsimp only [a]
    calc ‖(-(1 / 2 : ℝ) : ℂ) - ((c m / 2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(-(1 / 2 : ℝ) : ℂ)‖ + ‖((c m / 2 : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = 1 / 2 + c m / 2 := by
          rw [show (-(1 / 2 : ℝ) : ℂ) = (((-(1 / 2 : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_neg,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hc_nonneg m hmA hmB])]
  have hnorm_diff (j : ℕ) (hj : j ∈ range L) :
      ‖(a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ = (c (A + j) - c (A + j + 1)) / 2 := by
    have hjB : A + j + 1 < B := by have := mem_range.mp hj; omega
    have hsub : a (A + j + 1) - a (A + j) =
        (((c (A + j) - c (A + j + 1)) / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [a]
      push_cast
      ring
    rw [norm_mul, show ‖z (A + j + 1)‖ = 1 from norm_ePhase _, mul_one, hsub, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hc_anti (A + j) (by omega) hjB])]
  have htelesc : (∑ j ∈ range L, (c (A + j) - c (A + j + 1)) / 2) =
      (c A - c (A + L)) / 2 := by
    have h1 : (∑ j ∈ range L, (c (A + j) - c (A + j + 1)) / 2) =
        (∑ j ∈ range L, (c (A + j) - c (A + j + 1))) / 2 := (Finset.sum_div ..).symm
    rw [h1]
    congr 1
    induction L with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : A + (k + 1) = A + k + 1 := by omega
      rw [this]
      ring
  have hnorm_sum_diff :
      ‖∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ ≤
        (c A - c (A + L)) / 2 := by
    calc _ ≤ ∑ j ∈ range L, ‖(a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ range L, (c (A + j) - c (A + j + 1)) / 2 := sum_congr rfl hnorm_diff
      _ = (c A - c (A + L)) / 2 := htelesc
  have hcA_le : c A ≤ 1 / (Real.pi * θ) := by
    have hd0 : 0 < Real.pi * (φ (A + 1) - φ A) :=
      mul_pos Real.pi_pos (lt_of_lt_of_le hθ (hstep_lo A le_rfl hAB))
    have hd1 : Real.pi * (φ (A + 1) - φ A) ≤ Real.pi / 2 := by
      linarith [mul_le_mul_of_nonneg_left (hstep_hi A le_rfl hAB) Real.pi_pos.le]
    calc c A ≤ 1 / (Real.pi * (φ (A + 1) - φ A)) := cos_div_sin_le_inv hd0 hd1
      _ ≤ 1 / (Real.pi * θ) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (hstep_lo A le_rfl hAB) Real.pi_pos.le)
  have ha1 : ‖a (A + L) * z (A + L + 1)‖ ≤ 1 / 2 + c (A + L) / 2 := by
    rw [norm_mul, show ‖z (A + L + 1)‖ = 1 from norm_ePhase _, mul_one]
    exact hnorm_a (A + L) (by omega) (by omega)
  have ha2 : ‖a A * z A‖ ≤ 1 / 2 + c A / 2 := by
    rw [norm_mul, show ‖z A‖ = 1 from norm_ePhase _, mul_one]
    exact hnorm_a A le_rfl hAB
  rw [hsplit]
  calc ‖(∑ j ∈ range (L + 1), ePhase (φ (A + j))) + ePhase (φ B)‖
      ≤ ‖∑ j ∈ range (L + 1), ePhase (φ (A + j))‖ + ‖ePhase (φ B)‖ := norm_add_le _ _
    _ = ‖a (A + L) * z (A + L + 1) - a A * z A -
          ∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ + 1 := by
        rw [hsum_eq, norm_ePhase]
    _ ≤ ‖a (A + L) * z (A + L + 1) - a A * z A‖ +
          ‖∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ + 1 := by
        linarith [norm_sub_le (a (A + L) * z (A + L + 1) - a A * z A)
          (∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1))]
    _ ≤ (‖a (A + L) * z (A + L + 1)‖ + ‖a A * z A‖) +
          ‖∑ j ∈ range L, (a (A + j + 1) - a (A + j)) * z (A + j + 1)‖ + 1 := by
        linarith [norm_sub_le (a (A + L) * z (A + L + 1)) (a A * z A)]
    _ ≤ ((1 / 2 + c (A + L) / 2) + (1 / 2 + c A / 2)) + (c A - c (A + L)) / 2 + 1 := by
        linarith [ha1, ha2, hnorm_sum_diff]
    _ = c A + 2 := by ring
    _ ≤ 1 / (Real.pi * θ) + 2 := by linarith

/-- Kuzmin-Landau bound for monotone nonincreasing positive phase steps in `[theta, 1/2]`
(obtained by index reversal and conjugation). -/
theorem kuzmin_landau_decreasing (φ : ℕ → ℝ) (A B : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hstep_lo : ∀ m, A ≤ m → m < B → θ ≤ φ (m + 1) - φ m)
    (hstep_hi : ∀ m, A ≤ m → m < B → φ (m + 1) - φ m ≤ 1 / 2)
    (hanti : ∀ m, A ≤ m → m + 1 < B → φ (m + 2) - φ (m + 1) ≤ φ (m + 1) - φ m) :
    ‖∑ m ∈ Icc A B, ePhase (φ m)‖ ≤ 1 / (Real.pi * θ) + 2 := by
  by_cases hAB : B < A
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
    positivity
  push Not at hAB
  let ψ (k : ℕ) : ℝ := -φ (A + B - k)
  have hrev : star (∑ m ∈ Icc A B, ePhase (φ m)) = ∑ k ∈ Icc A B, ePhase (ψ k) := by
    rw [star_sum]
    refine Finset.sum_bij (fun m _ => A + B - m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ h
      obtain ⟨_, h1b⟩ := mem_Icc.mp hm₁
      obtain ⟨_, h2b⟩ := mem_Icc.mp hm₂
      omega
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Icc.mp hk
      exact ⟨A + B - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      obtain ⟨_, h2⟩ := mem_Icc.mp hm
      have hback : A + B - (A + B - m) = m := by omega
      simp only [ψ, hback, star_ePhase]
  rw [← norm_star, hrev]
  apply kuzmin_landau_increasing ψ A B θ hθ
  · intro k hkA hkB
    have hstep : ψ (k + 1) - ψ k = φ (A + B - k - 1 + 1) - φ (A + B - k - 1) := by
      dsimp only [ψ]
      have h1 : A + B - (k + 1) = A + B - k - 1 := by omega
      have h2 : A + B - k - 1 + 1 = A + B - k := by omega
      rw [h1, h2]
      ring
    rw [hstep]
    exact hstep_lo (A + B - k - 1) (by omega) (by omega)
  · intro k hkA hkB
    have hstep : ψ (k + 1) - ψ k = φ (A + B - k - 1 + 1) - φ (A + B - k - 1) := by
      dsimp only [ψ]
      have h1 : A + B - (k + 1) = A + B - k - 1 := by omega
      have h2 : A + B - k - 1 + 1 = A + B - k := by omega
      rw [h1, h2]
      ring
    rw [hstep]
    exact hstep_hi (A + B - k - 1) (by omega) (by omega)
  · intro k hkA hkB
    have h1 : ψ (k + 1) - ψ k = φ (A + B - k - 2 + 2) - φ (A + B - k - 2 + 1) := by
      dsimp only [ψ]
      have ha : φ (A + B - (k + 1)) = φ (A + B - k - 2 + 1) := by congr 1; omega
      have hb : φ (A + B - k) = φ (A + B - k - 2 + 2) := by congr 1; omega
      rw [ha, hb]
      ring
    have h2 : ψ (k + 2) - ψ (k + 1) = φ (A + B - k - 2 + 1) - φ (A + B - k - 2) := by
      dsimp only [ψ]
      have ha : φ (A + B - (k + 2)) = φ (A + B - k - 2) := congrArg φ (by omega)
      have hb : φ (A + B - (k + 1)) = φ (A + B - k - 2 + 1) := congrArg φ (by omega)
      rw [ha, hb]
      ring
    rw [h1, h2]
    exact hanti (A + B - k - 2) (by omega) (by omega)

/-- Kuzmin-Landau bound for negative phase steps `φ(m+1) - φ(m) in [-1/2, -theta]`
that are monotone nondecreasing (so `-φ` has positive nonincreasing steps). -/
theorem kuzmin_landau_neg_increasing (φ : ℕ → ℝ) (A B : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hstep_lo : ∀ m, A ≤ m → m < B → -(1 / 2 : ℝ) ≤ φ (m + 1) - φ m)
    (hstep_hi : ∀ m, A ≤ m → m < B → φ (m + 1) - φ m ≤ -θ)
    (hmono : ∀ m, A ≤ m → m + 1 < B → φ (m + 1) - φ m ≤ φ (m + 2) - φ (m + 1)) :
    ‖∑ m ∈ Icc A B, ePhase (φ m)‖ ≤ 1 / (Real.pi * θ) + 2 := by
  have hconj : star (∑ m ∈ Icc A B, ePhase (φ m)) = ∑ m ∈ Icc A B, ePhase (-φ m) := by
    rw [star_sum]
    exact sum_congr rfl (fun m _ => star_ePhase (φ m))
  rw [← norm_star, hconj]
  apply kuzmin_landau_decreasing (fun m => -φ m) A B θ hθ
  · intro m hmA hmB; linarith [hstep_hi m hmA hmB]
  · intro m hmA hmB; linarith [hstep_lo m hmA hmB]
  · intro m hmA hmB; linarith [hmono m hmA hmB]

/-! ## Section 3: Pillar 1 — Archimedean and Nonnegative Pretentiousness Barriers -/

/-- Completely multiplicative archimedean twist `f_T(m) = m^(-2 pi i T)` for `m >= 1`. -/
noncomputable def archimedeanTwist (T : ℝ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else Complex.exp (((-(2 * Real.pi * T * Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I)

/-- Nonnegative bounded real pretentious weight `g_T(m) = 1 + cos(2 pi T log m)` for `m >= 1`. -/
noncomputable def nonnegArchimedeanWeight (T : ℝ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else ((1 + Real.cos (2 * Real.pi * T * Real.log (m : ℝ)) : ℝ) : ℂ)

theorem archimedeanTwist_eq_cpow (T : ℝ) {m : ℕ} (hm : 0 < m) :
    archimedeanTwist T m = ((m : ℝ) : ℂ) ^ ((-(2 * Real.pi * T : ℝ) : ℂ) * Complex.I) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  simp only [archimedeanTwist, hm0, ↓reduceIte]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmR.ne'),
    ← Complex.ofReal_log hmR.le]
  congr 1
  push_cast
  ring

theorem archimedeanTwist_mul (T : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    archimedeanTwist T (a * b) = archimedeanTwist T a * archimedeanTwist T b := by
  have hab : a * b ≠ 0 := (Nat.mul_pos ha hb).ne'
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [archimedeanTwist, hab, ha.ne', hb.ne', ↓reduceIte]
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul haR hbR]
  congr 1
  push_cast
  ring

theorem archimedeanTwist_norm (T : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖archimedeanTwist T m‖ = 1 := by
  simp only [archimedeanTwist, hm.ne', ↓reduceIte]
  exact Complex.norm_exp_ofReal_mul_I _

theorem archimedeanTwist_l2_mass (T : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ range N, ‖archimedeanTwist T m‖ ^ 2) = (N - 1 : ℝ) := by
  rw [show range N = insert 0 (Ico 1 N) by
    ext m; simp only [mem_range, mem_insert, mem_Ico]; omega,
    sum_insert (by simp)]
  have hzero : ‖archimedeanTwist T 0‖ ^ 2 = 0 := by simp [archimedeanTwist]
  rw [hzero, zero_add]
  have h1 : (∑ m ∈ Ico 1 N, ‖archimedeanTwist T m‖ ^ 2) = ∑ _m ∈ Ico 1 N, (1 : ℝ) := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [archimedeanTwist_norm T (mem_Ico.mp hm).1, one_pow]
  rw [h1, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]

private lemma u_sub_log_one_add_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(u - Real.log (1 + u)) - u ^ 2 / 2| ≤ 2 / 3 * |u| ^ 3 := by
  by_cases hsign : 0 ≤ u
  · have hu1 : u ≤ 1 / 2 := (abs_le.mp hu).2
    rw [abs_of_nonneg hsign]
    have hupper : u - Real.log (1 + u) ≤ u ^ 2 / 2 + 2 / 3 * u ^ 3 := by
      let g : ℝ → ℝ := fun t => t ^ 2 / 2 + 2 / 3 * t ^ 3 - (t - Real.log (1 + t))
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt g (t + 2 * t ^ 2 - (1 - (1 + t)⁻¹)) t := by
        intro t ht
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
        have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
          simpa [one_div] using h1.log (by linarith [ht.1] : 1 + t ≠ 0)
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by ring] using
            (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 * t ^ 2) t := by
          have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
          have hval : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 := by norm_num; ring
          rwa [hval] at h
        exact (ha.add hb).sub ((hasDerivAt_id t).sub hlog)
      have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
        · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have hts := interior_subset ht
          rw [(hd t hts).deriv]
          have ht1 : 0 < 1 + t := by linarith [hts.1]
          have hcalc : t + 2 * t ^ 2 - (1 - (1 + t)⁻¹) =
              t ^ 2 * (1 + 2 * (1 + t)) / (1 + t) := by
            field_simp [ht1.ne']
            ring
          rw [hcalc]
          positivity
      have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hsign, hu1⟩ hsign
      simp only [g, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div,
        mul_zero, add_zero, Real.log_one, sub_self] at h0
      linarith
    have hlower : u ^ 2 / 2 - 2 / 3 * u ^ 3 ≤ u - Real.log (1 + u) := by
      let g : ℝ → ℝ := fun t => (t - Real.log (1 + t)) - (t ^ 2 / 2 - 2 / 3 * t ^ 3)
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt g (1 - (1 + t)⁻¹ - (t - 2 * t ^ 2)) t := by
        intro t ht
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
        have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
          simpa [one_div] using h1.log (by linarith [ht.1] : 1 + t ≠ 0)
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by ring] using
            (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 * t ^ 2) t := by
          have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
          have hval : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 := by norm_num; ring
          rwa [hval] at h
        exact ((hasDerivAt_id t).sub hlog).sub (ha.sub hb)
      have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
        · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have hts := interior_subset ht
          rw [(hd t hts).deriv]
          have ht1 : 0 < 1 + t := by linarith [hts.1]
          have hcalc : 1 - (1 + t)⁻¹ - (t - 2 * t ^ 2) =
              t ^ 2 * (2 * (1 + t) - 1) / (1 + t) := by
            field_simp [ht1.ne']
            ring
          rw [hcalc]
          have hnum : 0 ≤ 2 * (1 + t) - 1 := by linarith [hts.1]
          positivity
      have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hsign, hu1⟩ hsign
      simp only [g, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div,
        mul_zero, add_zero, Real.log_one, sub_self] at h0
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hsign
    set v : ℝ := -u with hv_def
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 / 2 := by linarith [(abs_le.mp hu).1]
    have habs : |u| = v := by rw [abs_of_neg hsign]
    rw [habs, show u = -v by linarith, show (-v) ^ 2 = v ^ 2 by ring,
      show 1 + -v = 1 - v by ring]
    have hupper : -v - Real.log (1 - v) ≤ v ^ 2 / 2 + 2 / 3 * v ^ 3 := by
      let g : ℝ → ℝ := fun t => t ^ 2 / 2 + 2 / 3 * t ^ 3 - (-t - Real.log (1 - t))
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt g (t + 2 * t ^ 2 - (-1 - (-(1 - t)⁻¹))) t := by
        intro t ht
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
        have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
          simpa [div_eq_mul_inv] using h1.log (by linarith [ht.2] : 1 - t ≠ 0)
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by ring] using
            (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 * t ^ 2) t := by
          have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
          have hval : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 := by norm_num; ring
          rwa [hval] at h
        exact (ha.add hb).sub ((hasDerivAt_id t).neg.sub hlog)
      have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
        · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have hts := interior_subset ht
          rw [(hd t hts).deriv]
          have ht1 : 0 < 1 - t := by linarith [hts.2]
          have hcalc : t + 2 * t ^ 2 - (-1 - (-(1 - t)⁻¹)) =
              t ^ 2 * (2 * (1 - t) - 1) / (1 - t) := by
            field_simp [ht1.ne']
            ring
          rw [hcalc]
          have hnum : 0 ≤ 2 * (1 - t) - 1 := by linarith [hts.2]
          positivity
      have h0 : g 0 ≤ g v := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
      simp only [g, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div,
        mul_zero, neg_zero, sub_zero, Real.log_one, sub_self] at h0
      linarith
    have hlower : v ^ 2 / 2 - 2 / 3 * v ^ 3 ≤ -v - Real.log (1 - v) := by
      let g : ℝ → ℝ := fun t => (-t - Real.log (1 - t)) - (t ^ 2 / 2 - 2 / 3 * t ^ 3)
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt g (-1 - (-(1 - t)⁻¹) - (t - 2 * t ^ 2)) t := by
        intro t ht
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
        have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
          simpa [div_eq_mul_inv] using h1.log (by linarith [ht.2] : 1 - t ≠ 0)
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by ring] using
            (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 * t ^ 2) t := by
          have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
          have hval : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 := by norm_num; ring
          rwa [hval] at h
        exact ((hasDerivAt_id t).neg.sub hlog).sub (ha.sub hb)
      have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
        · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have hts := interior_subset ht
          rw [(hd t hts).deriv]
          have ht1 : 0 < 1 - t := by linarith [hts.2]
          have hcalc : -1 - (-(1 - t)⁻¹) - (t - 2 * t ^ 2) =
              t ^ 2 * (1 + 2 * (1 - t)) / (1 - t) := by
            field_simp [ht1.ne']
            ring
          rw [hcalc]
          positivity
      have h0 : g 0 ≤ g v := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
      simp only [g, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div,
        mul_zero, neg_zero, sub_zero, Real.log_one, sub_self] at h0
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma log_succ_sub_log {m : ℕ} (hm : 0 < m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) = Real.log (1 + 1 / (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.log_div (by positivity) hmR.ne']
  congr 1
  push_cast
  field_simp

private lemma archPhase_step (q : ℕ) (T : ℝ) {m : ℕ} (hm : 0 < m) :
    (((m + 1 : ℕ) : ℝ) / (q : ℝ) - T * Real.log ((m + 1 : ℕ) : ℝ)) -
      ((m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ)) =
      1 / (q : ℝ) - T * Real.log (1 + 1 / (m : ℝ)) := by
  have hlog := log_succ_sub_log hm
  have h1 : ((m + 1 : ℕ) : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
    push_cast; ring
  calc (((m + 1 : ℕ) : ℝ) / (q : ℝ) - T * Real.log ((m + 1 : ℕ) : ℝ)) -
        ((m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ))
      = (((m + 1 : ℕ) : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ)) -
          T * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by ring
    _ = 1 / (q : ℝ) - T * Real.log (1 + 1 / (m : ℝ)) := by rw [h1, hlog]

private lemma archPhase_step_mono (q : ℕ) (T : ℝ) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    let φ : ℕ → ℝ := fun k => (k : ℝ) / (q : ℝ) - T * Real.log (k : ℝ)
    φ (m + 1) - φ m ≤ φ (m + 2) - φ (m + 1) := by
  dsimp only
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [archPhase_step q T (by omega), archPhase_step q T (by omega)]
  have hle : Real.log (1 + 1 / ((m + 1 : ℕ) : ℝ)) ≤ Real.log (1 + 1 / (m : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hmR (by push_cast; linarith)
    linarith
  nlinarith

private lemma archimedean_left_tail_bound (q : ℕ) (T : ℝ) (hT : 0 < T) (hq : 0 < (q : ℝ)) :
    ‖∑ m ∈ Icc (⌈4 * T⌉₊ + 1) (⌈(q : ℝ) * T - (85 / 100 : ℝ) * ((q : ℝ) * Real.sqrt T)⌉₊ - 1),
      ePhase ((m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ))‖ ≤
      1 / (Real.pi * ((85 / 100 : ℝ) / ((q : ℝ) * Real.sqrt T))) + 2 := by
  let x0 : ℝ := (q : ℝ) * T
  let L : ℝ := (q : ℝ) * Real.sqrt T
  let φ : ℕ → ℝ := fun k => (k : ℝ) / (q : ℝ) - T * Real.log (k : ℝ)
  change ‖∑ m ∈ Icc (⌈4 * T⌉₊ + 1) (⌈x0 - (85 / 100 : ℝ) * L⌉₊ - 1), ePhase (φ m)‖ ≤
    1 / (Real.pi * ((85 / 100 : ℝ) / L)) + 2
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_sq : L ^ 2 = (q : ℝ) * x0 := by
    dsimp only [L, x0]; rw [mul_pow, Real.sq_sqrt hT.le]; ring
  apply kuzmin_landau_neg_increasing φ _ _ ((85 / 100 : ℝ) / L) (by positivity)
  · intro m hm1 _
    have hmR : 4 * T ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * T⌉₊ ≤ m by omega))
    have hmpos : (0 : ℝ) < m := by linarith
    rw [archPhase_step q T (by exact_mod_cast hmpos)]
    have hlog : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)]
    have hTm : T * (1 / (m : ℝ)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hmpos]; linarith
    have h1q : 0 ≤ 1 / (q : ℝ) := by positivity
    nlinarith
  · intro m hm1 hm2
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    rw [archPhase_step q T (by omega)]
    have hlog : 1 / ((m : ℝ) + 1) ≤ Real.log (1 + 1 / (m : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)
      have hid : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp [hmpos.ne']; ring
      rwa [hid] at h
    have hm1_le : (m : ℝ) + 1 < x0 - (85 / 100 : ℝ) * L := by
      have hlt : m + 1 < ⌈x0 - (85 / 100 : ℝ) * L⌉₊ := by omega
      have hceil : ((m + 1 : ℕ) : ℝ) < x0 - (85 / 100 : ℝ) * L := (Nat.lt_ceil).mp hlt
      push_cast at hceil
      exact hceil
    have hx0_gt : (m : ℝ) + 1 < x0 := by linarith
    have hdiff : T / ((m : ℝ) + 1) - 1 / (q : ℝ) =
        (x0 - ((m : ℝ) + 1)) / ((q : ℝ) * ((m : ℝ) + 1)) := by
      dsimp only [x0]; field_simp [hm1pos.ne', hq.ne']
    have hgap : (85 / 100 : ℝ) / L ≤ T / ((m : ℝ) + 1) - 1 / (q : ℝ) := by
      rw [hdiff]
      calc (85 / 100 : ℝ) / L
          = ((85 / 100 : ℝ) * L) / ((q : ℝ) * x0) := by
              rw [← hL_sq, sq]; field_simp [hL_pos.ne']
        _ ≤ (x0 - ((m : ℝ) + 1)) / ((q : ℝ) * x0) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (x0 - ((m : ℝ) + 1)) / ((q : ℝ) * ((m : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_left hx0_gt.le hq.le)
    have hmul : T / ((m : ℝ) + 1) ≤ T * Real.log (1 + 1 / (m : ℝ)) := by
      rw [div_eq_mul_inv]
      simpa [one_div] using mul_le_mul_of_nonneg_left hlog hT.le
    linarith
  · intro m hm1 _
    exact archPhase_step_mono q T hT.le (by omega)

private lemma archimedean_right_tail_bound (N q : ℕ) (T : ℝ) (hT : 0 < T)
    (hq2 : (2 : ℝ) ≤ (q : ℝ)) (hsqrtT : (270 : ℝ) ≤ Real.sqrt T) :
    ‖∑ m ∈ Icc (⌊(q : ℝ) * T + (85 / 100 : ℝ) * ((q : ℝ) * Real.sqrt T)⌋₊ + 1) (N - 1),
      ePhase ((m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ))‖ ≤
      1 / (Real.pi * ((84 / 100 : ℝ) / ((q : ℝ) * Real.sqrt T))) + 2 := by
  let x0 : ℝ := (q : ℝ) * T
  let L : ℝ := (q : ℝ) * Real.sqrt T
  let φ : ℕ → ℝ := fun k => (k : ℝ) / (q : ℝ) - T * Real.log (k : ℝ)
  change ‖∑ m ∈ Icc (⌊x0 + (85 / 100 : ℝ) * L⌋₊ + 1) (N - 1), ePhase (φ m)‖ ≤
    1 / (Real.pi * ((84 / 100 : ℝ) / L)) + 2
  have hq : (0 : ℝ) < q := by linarith
  have hsqrtT_pos : 0 < Real.sqrt T := by linarith
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_sq : L ^ 2 = (q : ℝ) * x0 := by
    dsimp only [L, x0]; rw [mul_pow, Real.sq_sqrt hT.le]; ring
  have hL_le_x0 : L ≤ x0 / 270 := by
    have hL_eq : L = x0 / Real.sqrt T := by
      dsimp only [L, x0]; rw [eq_div_iff hsqrtT_pos.ne', mul_assoc, Real.mul_self_sqrt hT.le]
    rw [hL_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtT
  apply kuzmin_landau_increasing φ _ _ ((84 / 100 : ℝ) / L) (by positivity)
  · intro m hm1 _
    have hfl : x0 + (85 / 100 : ℝ) * L < (⌊x0 + (85 / 100 : ℝ) * L⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : (⌊x0 + (85 / 100 : ℝ) * L⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
      have : ((⌊x0 + (85 / 100 : ℝ) * L⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast at this; exact this
    have hm_gt : x0 + (85 / 100 : ℝ) * L < (m : ℝ) := by linarith
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm_gt
    rw [archPhase_step q T (by exact_mod_cast hmpos)]
    have hlog : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)]
    have hTm : T * Real.log (1 + 1 / (m : ℝ)) ≤ T / (m : ℝ) := by
      calc T * Real.log (1 + 1 / (m : ℝ))
          ≤ T * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog hT.le
        _ = T / (m : ℝ) := mul_one_div T (m : ℝ)
    have hTm2 : T / (m : ℝ) ≤ T / (x0 + (85 / 100 : ℝ) * L) :=
      div_le_div_of_nonneg_left hT.le (by positivity) hm_gt.le
    have h2 : 1 / (q : ℝ) - T / (x0 + (85 / 100 : ℝ) * L) =
        ((85 / 100 : ℝ) * L) / ((q : ℝ) * (x0 + (85 / 100 : ℝ) * L)) := by
      dsimp only [x0]; field_simp [hq.ne', (show x0 + (85 / 100 : ℝ) * L ≠ 0 by positivity)]
      ring
    have h3 : (84 / 100 : ℝ) / L ≤
        ((85 / 100 : ℝ) * L) / ((q : ℝ) * (x0 + (85 / 100 : ℝ) * L)) := by
      rw [div_le_div_iff₀ hL_pos (by positivity)]
      have : (84 / 100 : ℝ) * ((q : ℝ) * (x0 + (85 / 100 : ℝ) * L)) ≤ (85 / 100 : ℝ) * L ^ 2 := by
        rw [hL_sq]; nlinarith [hL_le_x0, hq]
      nlinarith [sq L]
    linarith
  · intro m hm1 _
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [archPhase_step q T (by omega)]
    have hlog0 : 0 ≤ Real.log (1 + 1 / (m : ℝ)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity])
    have h1q : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    nlinarith
  · intro m hm1 _
    exact archPhase_step_mono q T hT.le (by omega)

private lemma archimedean_main_window_lower (q : ℕ) (T : ℝ) (hT : 0 < T) (hq : 0 < (q : ℝ))
    (hsqrtT : (270 : ℝ) ≤ Real.sqrt T) (hL_ge : (1000 : ℝ) ≤ (q : ℝ) * Real.sqrt T) :
    (95 / 100 : ℝ) * ((q : ℝ) * Real.sqrt T) - 2 ≤
      ‖∑ m ∈ Icc ⌈(q : ℝ) * T - (85 / 100 : ℝ) * ((q : ℝ) * Real.sqrt T)⌉₊
          ⌊(q : ℝ) * T + (85 / 100 : ℝ) * ((q : ℝ) * Real.sqrt T)⌋₊,
        ePhase ((m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ))‖ := by
  let x0 : ℝ := (q : ℝ) * T
  let L : ℝ := (q : ℝ) * Real.sqrt T
  let φ : ℕ → ℝ := fun k => (k : ℝ) / (q : ℝ) - T * Real.log (k : ℝ)
  change (95 / 100 : ℝ) * L - 2 ≤
    ‖∑ m ∈ Icc ⌈x0 - (85 / 100 : ℝ) * L⌉₊ ⌊x0 + (85 / 100 : ℝ) * L⌋₊, ePhase (φ m)‖
  have hsqrtT_pos : 0 < Real.sqrt T := by linarith
  have hL_pos : 0 < L := by linarith
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  have hL_eq_x0 : L = x0 / Real.sqrt T := by
    dsimp only [L, x0]; rw [eq_div_iff hsqrtT_pos.ne', mul_assoc, Real.mul_self_sqrt hT.le]
  have hL_le_x0 : L ≤ x0 / 270 := by
    rw [hL_eq_x0]
    exact div_le_div_of_nonneg_left hx0_pos.le (by positivity) hsqrtT
  let φ0 : ℝ := x0 / (q : ℝ) - T * Real.log x0
  let A_out : ℕ := ⌈x0 - (85 / 100 : ℝ) * L⌉₊
  let B_out : ℕ := ⌊x0 + (85 / 100 : ℝ) * L⌋₊
  let rot : ℂ := Complex.exp (((-(2 * Real.pi * φ0 + Real.pi / 4) : ℝ) : ℂ) * Complex.I)
  have hrot_norm : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hterm_re (m : ℕ) :
      (rot * ePhase (φ m)).re = Real.cos (2 * Real.pi * (φ m - φ0) - Real.pi / 4) := by
    dsimp only [rot, ePhase]
    rw [← Complex.exp_add]
    have harg : (((-(2 * Real.pi * φ0 + Real.pi / 4) : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi * φ m : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (φ m - φ0) - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hphase_approx : ∀ m ∈ Icc A_out B_out,
      0 ≤ 2 * Real.pi * (φ m - φ0) ∧
      |2 * Real.pi * (φ m - φ0) - Real.pi * (((m : ℝ) - x0) / L) ^ 2| ≤ 1 / 20 := by
    intro m hm
    obtain ⟨hmA, hmB⟩ := mem_Icc.mp hm
    have hm_lo : x0 - (85 / 100 : ℝ) * L ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmA)
    have hm_hi : (m : ℝ) ≤ x0 + (85 / 100 : ℝ) * L :=
      (show (m : ℝ) ≤ (B_out : ℝ) by exact_mod_cast hmB).trans (Nat.floor_le (by positivity))
    let u : ℝ := ((m : ℝ) - x0) / x0
    have hu_abs : |u| ≤ (85 / 100 : ℝ) / Real.sqrt T := by
      dsimp only [u]
      rw [abs_div, abs_of_pos hx0_pos]
      have habs : |(m : ℝ) - x0| ≤ (85 / 100 : ℝ) * L := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(m : ℝ) - x0| / x0
          ≤ ((85 / 100 : ℝ) * L) / x0 := div_le_div_of_nonneg_right habs hx0_pos.le
        _ = (85 / 100 : ℝ) / Real.sqrt T := by
            rw [hL_eq_x0]; field_simp [hx0_pos.ne', hsqrtT_pos.ne']
    have hu_half : |u| ≤ 1 / 2 := hu_abs.trans (by rw [div_le_iff₀ hsqrtT_pos]; linarith)
    have h1u_eq : 1 + u = (m : ℝ) / x0 := by
      dsimp only [u]; field_simp [hx0_pos.ne']; ring
    have hmpos : (0 : ℝ) < m := by linarith
    have hdiff_eq : φ m - φ0 = T * (u - Real.log (1 + u)) := by
      dsimp only [φ, φ0]
      rw [h1u_eq, Real.log_div hmpos.ne' hx0_pos.ne']
      dsimp only [u, x0]
      field_simp [hq.ne', hT.ne']
      ring
    have hnonneg : 0 ≤ φ m - φ0 := by
      rw [hdiff_eq]
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u by
        linarith [(abs_le.mp hu_half).1])
      exact mul_nonneg hT.le (by linarith)
    refine ⟨mul_nonneg (by positivity) hnonneg, ?_⟩
    have hquad : 2 * Real.pi * (T * (u ^ 2 / 2)) = Real.pi * (((m : ℝ) - x0) / L) ^ 2 := by
      dsimp only [u]
      rw [div_pow, div_pow, hL_eq_x0, div_pow, Real.sq_sqrt hT.le]
      field_simp [hx0_pos.ne', hT.ne']
    have hrew : 2 * Real.pi * (φ m - φ0) - Real.pi * (((m : ℝ) - x0) / L) ^ 2 =
        2 * Real.pi * T * ((u - Real.log (1 + u)) - u ^ 2 / 2) := by
      rw [hdiff_eq, ← hquad]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * T)]
    have happrox := u_sub_log_one_add_approx hu_half
    have hu3 : |u| ^ 3 ≤ ((85 / 100 : ℝ) / Real.sqrt T) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_abs 3
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc (2 * Real.pi * T) * |(u - Real.log (1 + u)) - u ^ 2 / 2|
        ≤ (2 * Real.pi * T) * (2 / 3 * |u| ^ 3) :=
          mul_le_mul_of_nonneg_left happrox (by positivity)
      _ ≤ (2 * Real.pi * T) * (2 / 3 * ((85 / 100 : ℝ) / Real.sqrt T) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu3 (by norm_num)) (by positivity)
      _ = (4 / 3 : ℝ) * Real.pi * (85 / 100 : ℝ) ^ 3 / Real.sqrt T := by
          rw [div_pow, show Real.sqrt T ^ 3 = T * Real.sqrt T by
            rw [pow_succ, pow_two, Real.mul_self_sqrt hT.le]]
          field_simp [hT.ne', hsqrtT_pos.ne']
          ring
      _ ≤ (4 / 3 : ℝ) * 4 * (85 / 100 : ℝ) ^ 3 / 270 := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hsqrtT
          nlinarith
      _ ≤ 1 / 20 := by norm_num
  let A_in : ℕ := ⌈x0 - (68 / 100 : ℝ) * L⌉₊
  let B_in : ℕ := ⌊x0 + (68 / 100 : ℝ) * L⌋₊
  have hsub_in : Icc A_in B_in ⊆ Icc A_out B_out := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨(Nat.ceil_mono (by linarith)).trans h1, h2.trans (Nat.floor_mono (by linarith))⟩
  have hout_nonneg : ∀ m ∈ Icc A_out B_out, 0 ≤ (rot * ePhase (φ m)).re := by
    intro m hm
    rw [hterm_re]
    obtain ⟨h0, happ⟩ := hphase_approx m hm
    obtain ⟨hmA, hmB⟩ := mem_Icc.mp hm
    have hm_lo : x0 - (85 / 100 : ℝ) * L ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmA)
    have hm_hi : (m : ℝ) ≤ x0 + (85 / 100 : ℝ) * L :=
      (show (m : ℝ) ≤ (B_out : ℝ) by exact_mod_cast hmB).trans (Nat.floor_le (by positivity))
    have hrat : |((m : ℝ) - x0) / L| ≤ 85 / 100 := by
      rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (((m : ℝ) - x0) / L) ^ 2 ≤ (85 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrat 2
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hup : 2 * Real.pi * (φ m - φ0) ≤ 3 * Real.pi / 4 := by
      have := (abs_le.mp happ).2
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hin_ge : ∀ m ∈ Icc A_in B_in, (7 / 10 : ℝ) ≤ (rot * ePhase (φ m)).re := by
    intro m hm
    rw [hterm_re]
    obtain ⟨h0, happ⟩ := hphase_approx m (hsub_in hm)
    obtain ⟨hmA, hmB⟩ := mem_Icc.mp hm
    have hm_lo : x0 - (68 / 100 : ℝ) * L ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmA)
    have hm_hi : (m : ℝ) ≤ x0 + (68 / 100 : ℝ) * L :=
      (show (m : ℝ) ≤ (B_in : ℝ) by exact_mod_cast hmB).trans (Nat.floor_le (by positivity))
    have hrat : |((m : ℝ) - x0) / L| ≤ 68 / 100 := by
      rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (((m : ℝ) - x0) / L) ^ 2 ≤ (68 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrat 2
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hup : 2 * Real.pi * (φ m - φ0) ≤ Real.pi / 2 := by
      have := (abs_le.mp happ).2
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
    have habs : |2 * Real.pi * (φ m - φ0) - Real.pi / 4| ≤ Real.pi / 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (2 * Real.pi * (φ m - φ0) - Real.pi / 4) := by
      rw [← Real.cos_pi_div_four, ← Real.cos_abs (2 * Real.pi * (φ m - φ0) - Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
    have hsqrt2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hcard_in : (136 / 100 : ℝ) * L - 2 ≤ ((Icc A_in B_in).card : ℝ) := by
    have h1 : (A_in : ℝ) < x0 - (68 / 100 : ℝ) * L + 1 := Nat.ceil_lt_add_one (by linarith)
    have hfl : x0 + (68 / 100 : ℝ) * L < (B_in : ℝ) + 1 := Nat.lt_floor_add_one _
    have hAB_in : A_in ≤ B_in := by
      have : (A_in : ℝ) < (B_in : ℝ) := by linarith
      exact_mod_cast this.le
    rw [Nat.card_Icc]
    have hcast : ((B_in + 1 - A_in : ℕ) : ℝ) = (B_in : ℝ) + 1 - (A_in : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  calc (95 / 100 : ℝ) * L - 2
      ≤ ((136 / 100 : ℝ) * L - 2) * (7 / 10 : ℝ) := by linarith
    _ ≤ ((Icc A_in B_in).card : ℝ) * (7 / 10 : ℝ) := by gcongr
    _ = ∑ _m ∈ Icc A_in B_in, (7 / 10 : ℝ) := by simp
    _ ≤ ∑ m ∈ Icc A_in B_in, (rot * ePhase (φ m)).re := sum_le_sum hin_ge
    _ ≤ ∑ m ∈ Icc A_out B_out, (rot * ePhase (φ m)).re :=
        sum_le_sum_of_subset_of_nonneg hsub_in (fun m hm _ => hout_nonneg m hm)
    _ = (rot * ∑ m ∈ Icc A_out B_out, ePhase (φ m)).re := by
        rw [mul_sum, Complex.re_sum]
    _ ≤ ‖rot * ∑ m ∈ Icc A_out B_out, ePhase (φ m)‖ := Complex.re_le_norm _
    _ = ‖∑ m ∈ Icc A_out B_out, ePhase (φ m)‖ := by rw [norm_mul, hrot_norm, one_mul]

/-- Uniform stationary-phase lower bound: for `T = (3/4) sqrt N`, the completely
multiplicative archimedean twist `f_T(m) = m^(-2 pi i T)` attains amplitude at least
`(1/20) N^(3/4)` at `1/q` for every single prime `q in band N`. -/
theorem archimedean_pointwise_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ q ∈ band N,
        (1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
          ‖expSum N (archimedeanTwist (3 / 4 * Real.sqrt (N : ℝ))) (1 / (q : ℝ))‖ := by
  refine ⟨10 ^ 12, ?_⟩
  intro N hN q hq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN12 : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrtN_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hq4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2).trans
      Real.nat_sqrt_le_real_sqrt
  have hq_ge_half : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
    have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by linarith
  let T : ℝ := 3 / 4 * Real.sqrt (N : ℝ)
  have hT_ge : (750000 : ℝ) ≤ T := by dsimp [T]; linarith
  have hT_pos : 0 < T := by linarith
  have hsqrtT_ge : (860 : ℝ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsqrtT_pos : 0 < Real.sqrt T := by linarith
  let x0 : ℝ := (q : ℝ) * T
  let L : ℝ := (q : ℝ) * Real.sqrt T
  have hx0_lo : (3 / 8 : ℝ) * (N : ℝ) ≤ x0 := by
    dsimp only [x0, T]; nlinarith [Real.mul_self_sqrt hNpos.le]
  have hx0_hi : x0 ≤ (3 / 4 : ℝ) * (N : ℝ) := by
    dsimp only [x0, T]; nlinarith [Real.mul_self_sqrt hNpos.le]
  have hL_eq_x0 : L = x0 / Real.sqrt T := by
    dsimp only [L, x0]; rw [eq_div_iff hsqrtT_pos.ne', mul_assoc, Real.mul_self_sqrt hT_pos.le]
  have hN34_eq : (N : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    norm_num
  have hL_ge_N34 : (43 / 100 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ L := by
    have h34 : (86 / 100 : ℝ) ≤ Real.sqrt (3 / 4 : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hsqrtT_eq : Real.sqrt T = Real.sqrt (3 / 4 : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by
      dsimp only [T]; rw [Real.sqrt_mul (by norm_num)]
    rw [hN34_eq]; dsimp only [L]; rw [hsqrtT_eq]
    nlinarith [mul_le_mul hq_ge_half h34 (by positivity) (by positivity),
      Real.sqrt_nonneg (Real.sqrt (N : ℝ))]
  have hL_ge_big : (10 ^ 8 : ℝ) ≤ L := by
    have : (500000 : ℝ) ≤ (q : ℝ) := by linarith
    dsimp only [L]; nlinarith
  have hL_le_x0 : L ≤ x0 / 860 := by
    rw [hL_eq_x0]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtT_ge
  let φ (m : ℕ) : ℝ := (m : ℝ) / (q : ℝ) - T * Real.log (m : ℝ)
  let M0 : ℕ := ⌈4 * T⌉₊
  let A_out : ℕ := ⌈x0 - (85 / 100 : ℝ) * L⌉₊
  let B_out : ℕ := ⌊x0 + (85 / 100 : ℝ) * L⌋₊
  have hM0_lt_A : M0 + 1 < A_out := by
    have h1 : (M0 : ℝ) < 4 * T + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : x0 - (85 / 100 : ℝ) * L ≤ (A_out : ℝ) := Nat.le_ceil _
    have h3 : (4 * T + 1) + 2 < x0 - (85 / 100 : ℝ) * L := by
      have hNsq : (10 ^ 6 : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        nlinarith [Real.mul_self_sqrt hNpos.le]
      dsimp only [T] at *
      nlinarith
    have hR : ((M0 + 1 : ℕ) : ℝ) < (A_out : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hA_le_B : A_out ≤ B_out := by
    have h1 : (A_out : ℝ) < x0 - (85 / 100 : ℝ) * L + 1 := Nat.ceil_lt_add_one (by linarith)
    have hfl : x0 + (85 / 100 : ℝ) * L < (B_out : ℝ) + 1 := Nat.lt_floor_add_one _
    have hR : (A_out : ℝ) < (B_out : ℝ) := by linarith
    exact_mod_cast hR.le
  have hB_lt_N : B_out + 1 < N := by
    have h1 : (B_out : ℝ) ≤ x0 + (85 / 100 : ℝ) * L := Nat.floor_le (by positivity)
    have h2 : x0 + (85 / 100 : ℝ) * L + 2 < (N : ℝ) := by nlinarith
    have hR : ((B_out + 1 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hexp_eq : expSum N (archimedeanTwist T) (1 / (q : ℝ)) =
      ∑ m ∈ Icc 1 (N - 1), ePhase (φ m) := by
    unfold expSum
    rw [show range N = insert 0 (Icc 1 (N - 1)) by
      ext m; simp only [mem_range, mem_insert, mem_Icc]; omega,
      sum_insert (by simp)]
    have h0 : archimedeanTwist T 0 *
        Complex.exp (((2 * Real.pi * ((0 : ℕ) : ℝ) * (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.I) = 0 := by
      simp [archimedeanTwist]
    rw [h0, zero_add]
    refine sum_congr rfl (fun m hm => ?_)
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    simp only [archimedeanTwist, hm0, ↓reduceIte, ePhase, φ]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hpart :
      (∑ m ∈ Icc 1 (N - 1), ePhase (φ m)) =
        (∑ m ∈ Icc 1 M0, ePhase (φ m)) +
        (∑ m ∈ Icc (M0 + 1) (A_out - 1), ePhase (φ m)) +
        (∑ m ∈ Icc A_out B_out, ePhase (φ m)) +
        (∑ m ∈ Icc (B_out + 1) (N - 1), ePhase (φ m)) := by
    have hM0_ge1 : 1 ≤ M0 := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have h1 : Icc 1 (N - 1) = Icc 1 M0 ∪ Icc (M0 + 1) (N - 1) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hd1 : Disjoint (Icc 1 M0) (Icc (M0 + 1) (N - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
    have h2 : Icc (M0 + 1) (N - 1) = Icc (M0 + 1) (A_out - 1) ∪ Icc A_out (N - 1) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hd2 : Disjoint (Icc (M0 + 1) (A_out - 1)) (Icc A_out (N - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
    have h3 : Icc A_out (N - 1) = Icc A_out B_out ∪ Icc (B_out + 1) (N - 1) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hd3 : Disjoint (Icc A_out B_out) (Icc (B_out + 1) (N - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [h1, sum_union hd1, h2, sum_union hd2, h3, sum_union hd3]
    ring
  set S_init := ∑ m ∈ Icc 1 M0, ePhase (φ m)
  set S_left := ∑ m ∈ Icc (M0 + 1) (A_out - 1), ePhase (φ m)
  set S_main := ∑ m ∈ Icc A_out B_out, ePhase (φ m)
  set S_right := ∑ m ∈ Icc (B_out + 1) (N - 1), ePhase (φ m)
  have hinit_bound : ‖S_init‖ ≤ (1 / 100 : ℝ) * L := by
    calc ‖S_init‖
        ≤ ∑ m ∈ Icc 1 M0, ‖ePhase (φ m)‖ := norm_sum_le _ _
      _ = (M0 : ℝ) := by simp [norm_ePhase]
      _ ≤ 4 * T + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (1 / 100 : ℝ) * L := by
          have hT_le : T ≤ (3 / 2 : ℝ) * (q : ℝ) := by dsimp only [T]; linarith
          dsimp only [L]
          nlinarith only [hT_le, hsqrtT_ge, hq_pos, hq2]
  have hleft_bound : ‖S_left‖ ≤ 1 / (Real.pi * ((85 / 100 : ℝ) / L)) + 2 :=
    archimedean_left_tail_bound q T hT_pos hq_pos
  have hright_bound : ‖S_right‖ ≤ 1 / (Real.pi * ((84 / 100 : ℝ) / L)) + 2 :=
    archimedean_right_tail_bound N q T hT_pos hq2 (by linarith)
  have hmain_lower : (95 / 100 : ℝ) * L - 2 ≤ ‖S_main‖ :=
    archimedean_main_window_lower q T hT_pos hq_pos (by linarith) (by linarith)
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hleft_num : 1 / (Real.pi * ((85 / 100 : ℝ) / L)) ≤ (38 / 100 : ℝ) * L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (38 / 100 : ℝ) * Real.pi * (85 / 100 : ℝ) := by linarith only [hpi_gt]
    calc (1 : ℝ) ≤ (38 / 100 : ℝ) * Real.pi * (85 / 100 : ℝ) := h1
      _ = (38 / 100 : ℝ) * L * (Real.pi * ((85 / 100 : ℝ) / L)) := by
          field_simp [show L ≠ 0 by linarith]
  have hright_num : 1 / (Real.pi * ((84 / 100 : ℝ) / L)) ≤ (38 / 100 : ℝ) * L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (38 / 100 : ℝ) * Real.pi * (84 / 100 : ℝ) := by linarith only [hpi_gt]
    calc (1 : ℝ) ≤ (38 / 100 : ℝ) * Real.pi * (84 / 100 : ℝ) := h1
      _ = (38 / 100 : ℝ) * L * (Real.pi * ((84 / 100 : ℝ) / L)) := by
          field_simp [show L ≠ 0 by linarith]
  have htri : ‖S_main‖ ≤ ‖S_init + S_left + S_main + S_right‖ +
      ‖S_init‖ + ‖S_left‖ + ‖S_right‖ := by
    have hrew : S_main = (S_init + S_left + S_main + S_right) - (S_init + S_left + S_right) := by
      ring
    calc ‖S_main‖
        ≤ ‖S_init + S_left + S_main + S_right‖ + ‖S_init + S_left + S_right‖ := by
          conv_lhs => rw [hrew]
          exact norm_sub_le _ _
      _ ≤ ‖S_init + S_left + S_main + S_right‖ + (‖S_init + S_left‖ + ‖S_right‖) := by
          linarith only [norm_add_le (S_init + S_left) S_right]
      _ ≤ _ := by linarith only [norm_add_le S_init S_left]
  rw [hexp_eq, hpart]
  change (1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖S_init + S_left + S_main + S_right‖
  have hL_final : (15 / 100 : ℝ) * L ≤ ‖S_init + S_left + S_main + S_right‖ := by
    linarith only [hmain_lower, hinit_bound, hleft_bound, hright_bound,
      hleft_num, hright_num, htri, hL_ge_big]
  linarith only [hL_final, hL_ge_N34, Real.rpow_nonneg hNpos.le (3 / 4 : ℝ)]

/-- Headline Target A Barrier (Archimedean Pretentiousness):
for all sufficiently large `N`, the completely multiplicative unit-modulus sequence
`f_N(m) = m^(-2 pi i (3/4) sqrt N)` has `L^2` mass `<= N` yet attains quadratic mean
at least `(1/1600) N^2 / log N` over `band N` even with fixed numerator `a(q) = 1`. -/
theorem archimedean_quadratic_mean_barrier :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let f := archimedeanTwist (3 / 4 * Real.sqrt (N : ℝ))
      (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a * f b) ∧
      (∀ m : ℕ, 0 < m → ‖f m‖ = 1) ∧
      (∑ m ∈ range N, ‖f m‖ ^ 2) ≤ (N : ℝ) ∧
      reduced (fun _ => 1) ∧
      (1 / 1600 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤ energy N (fun _ => 1) f := by
  obtain ⟨N₁, hN₁⟩ := archimedean_pointwise_lower
  obtain ⟨N₂, hN₂⟩ := band_card_lower
  refine ⟨max (max N₁ N₂) 4, ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  dsimp only
  refine ⟨fun a b ha hb => archimedeanTwist_mul _ ha hb,
    fun m hm => archimedeanTwist_norm _ hm, ?_, ?_, ?_⟩
  · rw [archimedeanTwist_l2_mass _ N (by omega)]
    linarith
  · intro q hq
    exact ⟨hq.one_lt, Nat.coprime_one_left q⟩
  · have hpt := hN₁ N hN1
    have hcard := hN₂ N hN2
    have hsq_exp : Real.sqrt (N : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos,
        ← Real.rpow_two (N : ℝ)]
      congr 1; norm_num
    calc (1 / 1600 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ)
        = (Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ))) *
            ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [mul_pow, ← hsq_exp]
          field_simp [hlog_pos.ne']
          ring
      _ ≤ ((band N).card : ℝ) * ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ _q ∈ band N, ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by simp
      _ ≤ ∑ q ∈ band N,
            ‖expSum N (archimedeanTwist (3 / 4 * Real.sqrt (N : ℝ))) (((1 : ℕ) : ℝ) / (q : ℝ))‖ ^ 2 := by
          refine sum_le_sum (fun q hq => ?_)
          simpa only [Nat.cast_one] using
            pow_le_pow_left₀ (by positivity) (hpt q hq) 2

/-- Formal refutation of any sub-quadratic bound `N^theta` (`theta < 2`, including
`23/12 + eta` for `eta < 1/12`) for general completely multiplicative unit-modulus
sequences, even with fixed numerator `a(q) = 1`. -/
theorem archimedean_refutes_generic_subquadratic (θ : ℝ) (hθ : θ < 2) :
    ¬ (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ f : ℕ → ℂ,
          (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a * f b) →
          (∀ m : ℕ, 0 < m → ‖f m‖ = 1) →
          (∑ m ∈ range N, ‖f m‖ ^ 2) ≤ (N : ℝ) →
          energy N (fun _ => 1) f ≤ (N : ℝ) ^ θ) := by
  intro ⟨N₁, hbound⟩
  obtain ⟨N₂, hbar⟩ := archimedean_quadratic_mean_barrier
  have hd : 0 < 2 - θ := by linarith
  have hlog : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) < (1 / 1600 : ℝ) * (N : ℝ) ^ (2 - θ) := by
    have h := (isLittleO_log_rpow_atTop hd).bound (show (0 : ℝ) < 1 / 3200 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
    have hrpos : 0 < (N : ℝ) ^ (2 - θ) := Real.rpow_pos_of_pos hNpos _
    linarith
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hlog
  let N := max (max N₁ N₂) (max N₃ 2)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hmul, hnorm, hl2, _, hlow⟩ := hbar N ((le_max_right N₁ N₂).trans (le_max_left _ _))
  have hup := hbound N ((le_max_left N₁ N₂).trans (le_max_left _ _)) _ hmul hnorm hl2
  have hlt := hN₃ N ((le_max_left N₃ 2).trans (le_max_right _ _))
  have hprod : (N : ℝ) ^ θ * (N : ℝ) ^ (2 - θ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hNpos, show θ + (2 - θ) = 2 by ring, Real.rpow_two]
  have hcontra : (N : ℝ) ^ θ < (1 / 1600 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
    rw [lt_div_iff₀ hlogpos]
    calc (N : ℝ) ^ θ * Real.log (N : ℝ)
        < (N : ℝ) ^ θ * ((1 / 1600 : ℝ) * (N : ℝ) ^ (2 - θ)) :=
          mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hNpos _)
      _ = (1 / 1600 : ℝ) * ((N : ℝ) ^ θ * (N : ℝ) ^ (2 - θ)) := by ring
      _ = (1 / 1600 : ℝ) * (N : ℝ) ^ 2 := by rw [hprod]
  linarith

/-- Sparse-bad-numerator spike survival of the Archimedean barrier:
even after filtering to the majority subset of `band N` where denominator energy is
`O(N^(3/2) log N)`, bad numerators are `O(log N) << N^(11/60)`, and `1/q` is a genuine
`N^(5/12)` spike above the modulus RMS, `archimedeanTwist` still achieves `>> N^2 / log N`. -/
theorem archimedean_sparse_spike_barrier :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let f := archimedeanTwist (3 / 4 * Real.sqrt (N : ℝ))
      let Ecap : ℝ := 8 * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log (N : ℝ)
      let Qsp := (band N).filter (fun q => denominatorEnergy N q f ≤ Ecap)
      Real.sqrt (N : ℝ) / (8 * Real.log (N : ℝ)) ≤ (Qsp.card : ℝ) ∧
      (∀ q ∈ Qsp,
        (((numerators q).filter
          (fun b : ℕ => (1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N f ((b : ℝ) / q)‖)).card : ℝ) ≤
          3200 * (Real.pi + 1) * Real.log (N : ℝ) ∧
        (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q f <
          ‖expSum N f (1 / (q : ℝ))‖ ^ 2) ∧
      (1 / 3200 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤
        ∑ q ∈ Qsp, ‖expSum N f (1 / (q : ℝ))‖ ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := archimedean_pointwise_lower
  obtain ⟨N₂, hN₂⟩ := band_card_lower
  have hlog_dom : ∀ᶠ N : ℕ in atTop,
      3200 * (Real.pi + 1) * Real.log (N : ℝ) < (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hc : 0 < 3200 * (Real.pi + 1) := by positivity
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).bound
      (show (0 : ℝ) < 1 / (6400 * (Real.pi + 1)) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
    have hmul := mul_le_mul_of_nonneg_left hN hc.le
    have hsimp : 3200 * (Real.pi + 1) * (1 / (6400 * (Real.pi + 1)) * (N : ℝ) ^ (1 / 12 : ℝ)) =
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by field_simp [hc.ne']; ring
    rw [hsimp] at hmul
    have hrpos : 0 < (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hNpos _
    linarith
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hlog_dom
  refine ⟨max (max N₁ N₂) (max N₃ 4), ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let f := archimedeanTwist (3 / 4 * Real.sqrt (N : ℝ))
  let Ecap : ℝ := 8 * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log (N : ℝ)
  let Qsp := (band N).filter (fun q => denominatorEnergy N q f ≤ Ecap)
  let Qhi := (band N).filter (fun q => ¬ denominatorEnergy N q f ≤ Ecap)
  have hls : (∑ q ∈ band N, denominatorEnergy N q f) ≤ (Real.pi + 1) * (N : ℝ) ^ 2 := by
    have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt f
    have hphase (k : ℕ) (x : ℝ) : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
    have hfull : (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q f) ≤
        (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖f m‖ ^ 2 := by
      simpa only [denominatorEnergy, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range,
        hphase] using hsieve
    have hband_sub : band N ⊆ Icc 1 N.sqrt := fun q hq => by
      obtain ⟨h2, hQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨by omega, hQ⟩
    have hl2 : (∑ m ∈ range N, ‖f m‖ ^ 2) ≤ (N : ℝ) := by
      rw [archimedeanTwist_l2_mass _ N (by omega)]; linarith
    have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    calc (∑ q ∈ band N, denominatorEnergy N q f)
        ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q f :=
          sum_le_sum_of_subset_of_nonneg hband_sub (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖f m‖ ^ 2 := hfull
      _ ≤ ((Real.pi + 1) * (N : ℝ)) * (N : ℝ) :=
          mul_le_mul (by linarith) hl2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (Real.pi + 1) * (N : ℝ) ^ 2 := by ring
  have hQhi_card : (Qhi.card : ℝ) ≤ Real.sqrt (N : ℝ) / (8 * Real.log (N : ℝ)) := by
    have hEcap_pos : 0 < Ecap := by dsimp only [Ecap]; positivity
    have hmarkov : (Qhi.card : ℝ) * Ecap ≤ (Real.pi + 1) * (N : ℝ) ^ 2 := by
      calc (Qhi.card : ℝ) * Ecap
          = ∑ _q ∈ Qhi, Ecap := by simp
        _ ≤ ∑ q ∈ Qhi, denominatorEnergy N q f :=
            sum_le_sum (fun q hq => le_of_not_ge (mem_filter.mp hq).2)
        _ ≤ ∑ q ∈ band N, denominatorEnergy N q f :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ (Real.pi + 1) * (N : ℝ) ^ 2 := hls
    rw [le_div_iff₀ (by positivity)]
    have hN32_sqrt : (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_two (N : ℝ)]
      congr 1; norm_num
    have hrew : (Qhi.card : ℝ) * (8 * Real.log (N : ℝ)) * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ) =
        (Qhi.card : ℝ) * Ecap := by dsimp only [Ecap]; ring
    have h2 : (Qhi.card : ℝ) * (8 * Real.log (N : ℝ)) * ((Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤
        Real.sqrt (N : ℝ) * ((Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
      calc _ = (Qhi.card : ℝ) * Ecap := by dsimp only [Ecap]; ring
        _ ≤ (Real.pi + 1) * (N : ℝ) ^ 2 := hmarkov
        _ = Real.sqrt (N : ℝ) * ((Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [← hN32_sqrt]; ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hQsp_card : Real.sqrt (N : ℝ) / (8 * Real.log (N : ℝ)) ≤ (Qsp.card : ℝ) := by
    have htot : Qsp.card + Qhi.card = (band N).card :=
      Finset.card_filter_add_card_filter_not _
    have htotR : (Qsp.card : ℝ) + (Qhi.card : ℝ) = ((band N).card : ℝ) := by exact_mod_cast htot
    have hhalf : Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ)) =
        2 * (Real.sqrt (N : ℝ) / (8 * Real.log (N : ℝ))) := by ring
    linarith [hN₂ N hN2, hhalf]
  have hpt := hN₁ N hN1
  refine ⟨hQsp_card, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqBand, hqE⟩ := mem_filter.mp hq
    let B := (numerators q).filter
      (fun b : ℕ => (1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N f ((b : ℝ) / q)‖)
    have hB_bound : (B.card : ℝ) ≤ 3200 * (Real.pi + 1) * Real.log (N : ℝ) := by
      have hsq : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; norm_num
      have h1 : (B.card : ℝ) * ((1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ Ecap := by
        calc (B.card : ℝ) * ((1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ))
            = ∑ _b ∈ B, ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
                rw [sum_const, nsmul_eq_mul, mul_pow, hsq]; ring
          _ ≤ ∑ b ∈ B, ‖expSum N f ((b : ℝ) / q)‖ ^ 2 :=
              sum_le_sum (fun b hb => pow_le_pow_left₀ (by positivity) (mem_filter.mp hb).2 2)
          _ ≤ denominatorEnergy N q f :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
          _ ≤ Ecap := hqE
      have hrew : Ecap = (3200 * (Real.pi + 1) * Real.log (N : ℝ)) *
          ((1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) := by dsimp only [Ecap]; ring
      rw [hrew] at h1
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hspike : (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q f <
        ‖expSum N f (1 / (q : ℝ))‖ ^ 2 := by
      have hsq : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; norm_num
      have hlow_sq : (1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) ≤ ‖expSum N f (1 / (q : ℝ))‖ ^ 2 := by
        calc (1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)
            = ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by rw [mul_pow, hsq]; ring
          _ ≤ ‖expSum N f (1 / (q : ℝ))‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) (hpt q hqBand) 2
      have hlt_E : (N : ℝ) ^ (-(1 / 12 : ℝ)) * Ecap < (1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
        have hdom := hN₃ N hN3
        have hinv : (N : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) = 1 := by
          rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
        have h1 : (N : ℝ) ^ (-(1 / 12 : ℝ)) * (3200 * (Real.pi + 1) * Real.log (N : ℝ)) < 1 := by
          calc _ < (N : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) :=
                mul_lt_mul_of_pos_left hdom (Real.rpow_pos_of_pos hNpos _)
            _ = 1 := hinv
        have hmul := mul_lt_mul_of_pos_right h1 (show 0 < (1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) by positivity)
        have hrew : (N : ℝ) ^ (-(1 / 12 : ℝ)) * (3200 * (Real.pi + 1) * Real.log (N : ℝ)) *
            ((1 / 400 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 12 : ℝ)) * Ecap := by
          dsimp only [Ecap]; ring
        linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqE (Real.rpow_nonneg hNpos.le _))
        (hlt_E.trans_le hlow_sq)
    exact ⟨hB_bound, hspike⟩
  · have hsq_exp : Real.sqrt (N : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos,
        ← Real.rpow_two (N : ℝ)]
      congr 1; norm_num
    calc (1 / 3200 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ)
        = (Real.sqrt (N : ℝ) / (8 * Real.log (N : ℝ))) *
            ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [mul_pow, ← hsq_exp]
          field_simp [hlogpos.ne']
          ring
      _ ≤ (Qsp.card : ℝ) * ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hQsp_card (sq_nonneg _)
      _ = ∑ _q ∈ Qsp, ((1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by simp
      _ ≤ ∑ q ∈ Qsp, ‖expSum N f (1 / (q : ℝ))‖ ^ 2 :=
          sum_le_sum (fun q hq => pow_le_pow_left₀ (by positivity)
            (hpt q (mem_filter.mp hq).1) 2)

/-- Real nonnegative bounded barrier: `g_N(m) = 1 + cos(2 pi (3/4) sqrt N log m) in [0, 2]`
has `L^2` mass `<= 4 N` and still attains `|S(N, 1/q)| >= (1/50) N^(3/4)` for every
`q in band N` and quadratic mean `>= (1/10000) N^2 / log N` at fixed numerator `1`. -/
theorem nonneg_cosine_archimedean_barrier :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let g := nonnegArchimedeanWeight (3 / 4 * Real.sqrt (N : ℝ))
      (∀ m : ℕ, 0 ≤ (g m).re ∧ (g m).re ≤ 2 ∧ (g m).im = 0) ∧
      (∑ m ∈ range N, ‖g m‖ ^ 2) ≤ 4 * (N : ℝ) ∧
      (∀ q ∈ band N, (1 / 50 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N g (1 / (q : ℝ))‖) ∧
      (1 / 10000 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤ energy N (fun _ => 1) g := by
  obtain ⟨N₁, hN₁⟩ := archimedean_pointwise_lower
  obtain ⟨N₂, hN₂⟩ := band_card_lower
  refine ⟨max (max N₁ N₂) (10 ^ 12), ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN12 : 10 ^ 12 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsqrtN_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hN12)
  let T : ℝ := 3 / 4 * Real.sqrt (N : ℝ)
  let f := archimedeanTwist T
  let g := nonnegArchimedeanWeight T
  have hg_props : ∀ m : ℕ, 0 ≤ (g m).re ∧ (g m).re ≤ 2 ∧ (g m).im = 0 := by
    intro m
    dsimp only [g, nonnegArchimedeanWeight]
    split_ifs with hm
    · norm_num
    · simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
      exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * T * Real.log (m : ℝ))],
        by linarith [Real.cos_le_one (2 * Real.pi * T * Real.log (m : ℝ))]⟩
  have hg_l2 : (∑ m ∈ range N, ‖g m‖ ^ 2) ≤ 4 * (N : ℝ) := by
    calc (∑ m ∈ range N, ‖g m‖ ^ 2)
        ≤ ∑ _m ∈ range N, (4 : ℝ) := by
          refine sum_le_sum (fun m _ => ?_)
          obtain ⟨hre0, hre2, him⟩ := hg_props m
          have hnorm : ‖g m‖ = (g m).re := by
            have heq : g m = ((g m).re : ℂ) := Complex.ext (by simp) (by simpa using him)
            conv_lhs => rw [heq]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0]
          rw [hnorm]
          nlinarith
      _ = 4 * (N : ℝ) := by simp [mul_comm]
  have hpt : ∀ q ∈ band N, (1 / 50 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N g (1 / (q : ℝ))‖ := by
    intro q hq
    have hqPrime : q.Prime := (mem_filter.mp hq).2.1
    have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2).trans
        Real.nat_sqrt_le_real_sqrt
    have hq_ge_half : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
      have hq4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
      have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    have hq_pos : (0 : ℝ) < q := by linarith
    -- Exact algebraic decomposition: `g(m) = 1 + (1/2) f(m) + (1/2) star(f(m))` for `m >= 1`
    let S1 : ℂ := ∑ m ∈ Icc 1 (N - 1), ePhase ((m : ℝ) / (q : ℝ))
    let Spos : ℂ := ∑ m ∈ Icc 1 (N - 1), ePhase ((m : ℝ) / (q : ℝ) + T * Real.log (m : ℝ))
    have hdecomp : expSum N g (1 / (q : ℝ)) =
        S1 + (1 / 2 : ℂ) * expSum N f (1 / (q : ℝ)) + (1 / 2 : ℂ) * Spos := by
      have hsplit_g (m : ℕ) (hm : 1 ≤ m) :
          g m * ePhase ((m : ℝ) / (q : ℝ)) =
            ePhase ((m : ℝ) / (q : ℝ)) +
            (1 / 2 : ℂ) * (f m * ePhase ((m : ℝ) / (q : ℝ))) +
            (1 / 2 : ℂ) * ePhase ((m : ℝ) / (q : ℝ) + T * Real.log (m : ℝ)) := by
        have hm0 : m ≠ 0 := by omega
        dsimp only [g, f, nonnegArchimedeanWeight, archimedeanTwist]
        simp only [hm0, ↓reduceIte]
        set θ : ℝ := 2 * Real.pi * T * Real.log (m : ℝ)
        have hcos : ((Real.cos θ : ℝ) : ℂ) =
            (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
          apply Complex.ext
          · simp only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.add_re,
              Complex.exp_ofReal_mul_I_re, Real.cos_neg]
            ring
          · simp only [Complex.ofReal_im, Complex.div_ofNat_im, Complex.add_im,
              Complex.exp_ofReal_mul_I_im, Real.sin_neg]
            ring
        have hpos_e : Complex.exp ((θ : ℂ) * Complex.I) * ePhase ((m : ℝ) / (q : ℝ)) =
            ePhase ((m : ℝ) / (q : ℝ) + T * Real.log (m : ℝ)) := by
          dsimp only [ePhase, θ]
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        have h1 : ((1 + Real.cos θ : ℝ) : ℂ) = 1 + ((Real.cos θ : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, hcos, add_mul, one_mul, div_mul_eq_mul_div, add_mul, hpos_e]
        ring
      have hrange : range N = insert 0 (Icc 1 (N - 1)) := by
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
      have hsum_g : expSum N g (1 / (q : ℝ)) =
          ∑ m ∈ Icc 1 (N - 1), g m * ePhase ((m : ℝ) / (q : ℝ)) := by
        unfold expSum
        rw [hrange, sum_insert (by simp)]
        have h0 : g 0 *
            Complex.exp (((2 * Real.pi * ((0 : ℕ) : ℝ) * (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.I) = 0 := by
          simp [g, nonnegArchimedeanWeight]
        rw [h0, zero_add]
        refine sum_congr rfl (fun m _ => by dsimp only [ePhase]; congr 2; push_cast; ring)
      have hsum_f : expSum N f (1 / (q : ℝ)) =
          ∑ m ∈ Icc 1 (N - 1), f m * ePhase ((m : ℝ) / (q : ℝ)) := by
        unfold expSum
        rw [hrange, sum_insert (by simp)]
        have h0 : f 0 *
            Complex.exp (((2 * Real.pi * ((0 : ℕ) : ℝ) * (1 / (q : ℝ)) : ℝ) : ℂ) * Complex.I) = 0 := by
          simp [f, archimedeanTwist]
        rw [h0, zero_add]
        refine sum_congr rfl (fun m _ => by dsimp only [ePhase]; congr 2; push_cast; ring)
      rw [hsum_g, hsum_f, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun m hm => hsplit_g m (mem_Icc.mp hm).1)
    -- Bound S1 using `kuzmin_landau_increasing` (constant step `1/q in [1/q, 1/2]`)
    have hS1_bound : ‖S1‖ ≤ (q : ℝ) / Real.pi + 2 := by
      have h := kuzmin_landau_increasing (fun m => (m : ℝ) / (q : ℝ)) 1 (N - 1) (1 / (q : ℝ))
        (by positivity)
        (fun m _ _ => by push_cast; rw [add_div]; linarith)
        (fun m _ _ => by
          push_cast; rw [add_div]
          have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith)
        (fun m _ _ => by push_cast; ring_nf; linarith)
      have hsimp : 1 / (Real.pi * (1 / (q : ℝ))) = (q : ℝ) / Real.pi := by
        field_simp [Real.pi_ne_zero, hq_pos.ne']
      rwa [hsimp] at h
    -- Bound Spos: trivial on `[1, ceil(4T)]`, Kuzmin-Landau decreasing on `[ceil(4T)+1, N-1]`
    have hSpos_bound : ‖Spos‖ ≤ 5 * Real.sqrt (N : ℝ) + 4 := by
      let M0 : ℕ := ⌈4 * T⌉₊
      have hM0_ge1 : 1 ≤ M0 := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by dsimp [T]; positivity)).ne'
      have hM0_lt : M0 < N - 1 := by
        have h1 : (M0 : ℝ) < 4 * T + 1 := Nat.ceil_lt_add_one (by dsimp [T]; positivity)
        have h2 : 4 * T + 2 < (N : ℝ) := by
          dsimp only [T]
          nlinarith [Real.mul_self_sqrt hNpos.le]
        have hR : (M0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        exact_mod_cast hR
      let ψ (m : ℕ) : ℝ := (m : ℝ) / (q : ℝ) + T * Real.log (m : ℝ)
      have hsplit : Spos = (∑ m ∈ Icc 1 M0, ePhase (ψ m)) +
          (∑ m ∈ Icc (M0 + 1) (N - 1), ePhase (ψ m)) := by
        have hu : Icc 1 (N - 1) = Icc 1 M0 ∪ Icc (M0 + 1) (N - 1) := by
          ext m; simp only [mem_Icc, mem_union]; omega
        have hd : Disjoint (Icc 1 M0) (Icc (M0 + 1) (N - 1)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
        dsimp only [Spos, ψ]
        rw [hu, sum_union hd]
      have h1 : ‖∑ m ∈ Icc 1 M0, ePhase (ψ m)‖ ≤ 3 * Real.sqrt (N : ℝ) + 1 := by
        calc _ ≤ ∑ m ∈ Icc 1 M0, ‖ePhase (ψ m)‖ := norm_sum_le _ _
          _ = (M0 : ℝ) := by simp [norm_ePhase]
          _ ≤ 4 * T + 1 := (Nat.ceil_lt_add_one (by dsimp [T]; positivity)).le
          _ = 3 * Real.sqrt (N : ℝ) + 1 := by dsimp only [T]; ring
      have h2 : ‖∑ m ∈ Icc (M0 + 1) (N - 1), ePhase (ψ m)‖ ≤ (q : ℝ) / Real.pi + 2 := by
        have hstep_ψ : ∀ m : ℕ, 0 < m →
            ψ (m + 1) - ψ m = 1 / (q : ℝ) + T * Real.log (1 + 1 / (m : ℝ)) := by
          intro m hm
          dsimp only [ψ]
          have hlog := log_succ_sub_log hm
          have h1 : ((m + 1 : ℕ) : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
            push_cast; ring
          calc ((m + 1 : ℕ) : ℝ) / (q : ℝ) + T * Real.log ((m + 1 : ℕ) : ℝ) -
                ((m : ℝ) / (q : ℝ) + T * Real.log (m : ℝ))
              = (((m + 1 : ℕ) : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ)) +
                  T * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by ring
            _ = 1 / (q : ℝ) + T * Real.log (1 + 1 / (m : ℝ)) := by rw [h1, hlog]
        have hkl := kuzmin_landau_decreasing ψ (M0 + 1) (N - 1) (1 / (q : ℝ)) (by positivity)
          (fun m hm _ => by
            rw [hstep_ψ m (by omega)]
            have hlog0 : 0 ≤ Real.log (1 + 1 / (m : ℝ)) :=
              Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity])
            nlinarith [show 0 ≤ T by dsimp [T]; positivity])
          (fun m hm _ => by
            have hmR : 4 * T ≤ (m : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (show M0 ≤ m by omega))
            have hmpos : (0 : ℝ) < m := by dsimp [T] at hmR; linarith
            rw [hstep_ψ m (by omega)]
            have hlog : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (m : ℝ) by positivity)]
            have hTm : T * (1 / (m : ℝ)) ≤ 1 / 4 := by
              rw [mul_one_div, div_le_iff₀ hmpos]; linarith
            have h1q : 1 / (q : ℝ) ≤ 1 / 4 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            nlinarith [show 0 ≤ T by dsimp [T]; positivity])
          (fun m hm _ => by
            have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
            rw [hstep_ψ m (by omega), hstep_ψ (m + 1) (by omega)]
            have hle : Real.log (1 + 1 / ((m + 1 : ℕ) : ℝ)) ≤ Real.log (1 + 1 / (m : ℝ)) := by
              apply Real.log_le_log (by positivity)
              linarith [one_div_le_one_div_of_le hmpos (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
            nlinarith [show 0 ≤ T by dsimp [T]; positivity])
        have hsimp : 1 / (Real.pi * (1 / (q : ℝ))) = (q : ℝ) / Real.pi := by
          field_simp [Real.pi_ne_zero, hq_pos.ne']
        rwa [hsimp] at hkl
      have hq_pi : (q : ℝ) / Real.pi ≤ Real.sqrt (N : ℝ) := by
        calc (q : ℝ) / Real.pi ≤ (q : ℝ) / 1 :=
              div_le_div_of_nonneg_left hq_pos.le zero_lt_one (by linarith [Real.pi_gt_three])
          _ = (q : ℝ) := div_one _
          _ ≤ Real.sqrt (N : ℝ) := hq_le_sqrt
      rw [hsplit]
      linarith [norm_add_le (∑ m ∈ Icc 1 M0, ePhase (ψ m))
        (∑ m ∈ Icc (M0 + 1) (N - 1), ePhase (ψ m))]
    have hf_low : (1 / 20 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N f (1 / (q : ℝ))‖ :=
      hN₁ N hN1 q hq
    have hq_pi : (q : ℝ) / Real.pi ≤ Real.sqrt (N : ℝ) := by
      calc (q : ℝ) / Real.pi ≤ (q : ℝ) / 1 :=
            div_le_div_of_nonneg_left hq_pos.le zero_lt_one (by linarith [Real.pi_gt_three])
        _ = (q : ℝ) := div_one _
        _ ≤ Real.sqrt (N : ℝ) := hq_le_sqrt
    have hsqrt_vs_34 : Real.sqrt (N : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h14 : (1000 : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) :=
        Real.le_sqrt_of_sq_le (by linarith)
      have hN34 : (N : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        norm_num
      rw [hN34]
      nlinarith
    have hN34_big : (10 ^ 9 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
    have htri : (1 / 2 : ℝ) * ‖expSum N f (1 / (q : ℝ))‖ ≤
        ‖expSum N g (1 / (q : ℝ))‖ + ‖S1‖ + (1 / 2 : ℝ) * ‖Spos‖ := by
      have hrew : (1 / 2 : ℂ) * expSum N f (1 / (q : ℝ)) =
          expSum N g (1 / (q : ℝ)) - (S1 + (1 / 2 : ℂ) * Spos) := by
        rw [hdecomp]; ring
      have hn : ‖(1 / 2 : ℂ) * expSum N f (1 / (q : ℝ))‖ =
          (1 / 2 : ℝ) * ‖expSum N f (1 / (q : ℝ))‖ := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      have hns : ‖(1 / 2 : ℂ) * Spos‖ = (1 / 2 : ℝ) * ‖Spos‖ := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      rw [← hn, hrew]
      linarith [norm_sub_le (expSum N g (1 / (q : ℝ))) (S1 + (1 / 2 : ℂ) * Spos),
        norm_add_le S1 ((1 / 2 : ℂ) * Spos), hns]
    linarith [hS1_bound, hSpos_bound, hf_low, hq_pi, hsqrt_vs_34, hN34_big, htri]
  refine ⟨hg_props, hg_l2, hpt, ?_⟩
  have hcard := hN₂ N hN2
  have hsq_exp : Real.sqrt (N : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos,
      ← Real.rpow_two (N : ℝ)]
    congr 1; norm_num
  calc (1 / 10000 : ℝ) * (N : ℝ) ^ 2 / Real.log (N : ℝ)
      = (Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ))) *
          ((1 / 50 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [mul_pow, ← hsq_exp]
        field_simp [hlogpos.ne']
        ring
    _ ≤ ((band N).card : ℝ) * ((1 / 50 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = ∑ _q ∈ band N, ((1 / 50 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by simp
    _ ≤ energy N (fun _ => 1) g := by
        unfold energy
        refine sum_le_sum (fun q hq => ?_)
        simpa only [Nat.cast_one] using pow_le_pow_left₀ (by positivity) (hpt q hq) 2

/-! ## Section 4: Pillar 2 — Bilinear Sparse-Multiple and Quadratic-Phase Barriers -/

/-- General bilinear exponential sum over `1 <= m <= M`, `1 <= k <= K`. -/
noncomputable def bilinearExpSum (M K : ℕ) (α β : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ k ∈ Icc 1 K, α m * β k * ePhase (((m * k : ℕ) : ℝ) * x)

private lemma ePhase_nat (n : ℕ) : ePhase (n : ℝ) = 1 := by
  unfold ePhase
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_nat_mul_two_pi_mul_I n

/-- Adversarial modular-inverse numerator selector: `a(q) = m0^(-1) mod q` for primes `q < m0`
and `1` otherwise. -/
noncomputable def modInvNumerator (m0 q : ℕ) : ℕ :=
  if q.Prime ∧ q < m0 then ((m0 : ZMod q)⁻¹).val else 1

theorem modInvNumerator_reduced {m0 : ℕ} (hm0 : m0.Prime) :
    reduced (modInvNumerator m0) := by
  intro q hq
  by_cases hlt : q < m0
  · have : Fact q.Prime := ⟨hq⟩
    have hndvd : ¬ q ∣ m0 := by
      intro hdvd
      rcases (Nat.dvd_prime hm0).mp hdvd with h1 | h2
      · exact hq.ne_one h1
      · omega
    have hm0_ne : (m0 : ZMod q) ≠ 0 := by
      intro h0
      exact hndvd ((ZMod.natCast_eq_zero_iff m0 q).mp h0)
    have hinv_ne : (m0 : ZMod q)⁻¹ ≠ 0 := inv_ne_zero hm0_ne
    have hval_lt : ((m0 : ZMod q)⁻¹).val < q := ZMod.val_lt _
    have hval_pos : 0 < ((m0 : ZMod q)⁻¹).val := by
      by_contra h0
      have hz : ((m0 : ZMod q)⁻¹).val = 0 := by omega
      apply hinv_ne
      rw [← ZMod.natCast_zmod_val ((m0 : ZMod q)⁻¹), hz, Nat.cast_zero]
    have hndvd_a : ¬ q ∣ ((m0 : ZMod q)⁻¹).val :=
      Nat.not_dvd_of_pos_of_lt hval_pos hval_lt
    have hcop : Nat.Coprime ((m0 : ZMod q)⁻¹).val q :=
      (hq.coprime_iff_not_dvd.mpr hndvd_a).symm
    simpa only [modInvNumerator, hq, hlt, and_self, ↓reduceIte] using ⟨hval_lt, hcop⟩
  · have hcond : ¬ (q.Prime ∧ q < m0) := fun h => hlt h.2
    simp only [modInvNumerator, hcond, ↓reduceIte]
    exact ⟨hq.one_lt, Nat.coprime_one_left q⟩

theorem modInvNumerator_mul_congr {m0 q : ℕ} (hm0 : m0.Prime) (hq : q.Prime) (hlt : q < m0) :
    ∃ t : ℕ, modInvNumerator m0 q * m0 = 1 + t * q := by
  have : Fact q.Prime := ⟨hq⟩
  have hndvd : ¬ q ∣ m0 := by
    intro hdvd
    rcases (Nat.dvd_prime hm0).mp hdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hm0_ne : (m0 : ZMod q) ≠ 0 := fun h0 => hndvd ((ZMod.natCast_eq_zero_iff m0 q).mp h0)
  have ha_eq : modInvNumerator m0 q = ((m0 : ZMod q)⁻¹).val := by
    simp only [modInvNumerator, hq, hlt, and_self, ↓reduceIte]
  have hval_pos : 0 < modInvNumerator m0 q := by
    rw [ha_eq]
    by_contra h0
    have hz : ((m0 : ZMod q)⁻¹).val = 0 := by omega
    apply inv_ne_zero hm0_ne
    rw [← ZMod.natCast_zmod_val ((m0 : ZMod q)⁻¹), hz, Nat.cast_zero]
  have hprod_ge1 : 1 ≤ modInvNumerator m0 q * m0 :=
    Nat.mul_pos hval_pos hm0.pos
  have hzmod : ((modInvNumerator m0 q * m0 - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub hprod_ge1, Nat.cast_mul, Nat.cast_one, ha_eq,
      ZMod.natCast_zmod_val, inv_mul_cancel₀ hm0_ne, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ q).mp hzmod
  refine ⟨t, ?_⟩
  have hsub := Nat.sub_add_cancel hprod_ge1
  linarith [mul_comm q t]

/-- Headline Target A Bilinear Barrier (Sparse-Multiple Modular-Inverse Witness):
for all sufficiently large `N` and every Type II bilinear box `(M, K)` with
`32 * sqrt N <= M`, `1 <= K`, `M * K <= N` (including `M = N^(2/3), K = N^(1/3)` and
the `doublePrimeTail` box `M = N^(17/24), K = N^(7/24)`), there exist a reduced numerator
choice `a` and nonnegative real sequences `alpha, beta` with exact `L^2` masses
`M` and `K` whose bilinear quadratic mean over `band N` is at least `(M * K)^2 / (1024 log N)`. -/
theorem bilinear_sparse_multiple_barrier :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ a : ℕ → ℕ, reduced a ∧
        ∀ M K : ℕ, 32 * N.sqrt ≤ M → 1 ≤ K → M * K ≤ N →
          ∃ α β : ℕ → ℂ,
            (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) = (M : ℝ) ∧
            (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) = (K : ℝ) ∧
            ((M : ℝ) * (K : ℝ)) ^ 2 / (1024 * Real.log (N : ℝ)) ≤
              ∑ q ∈ band N, ‖bilinearExpSum M K α β ((a q : ℝ) / (q : ℝ))‖ ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := band_card_lower
  refine ⟨max N₁ 16, ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsq4 : 4 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have h16pos : 16 * N.sqrt ≠ 0 := by omega
  obtain ⟨m0, hm0_prime, hm0_lo, hm0_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (16 * N.sqrt) h16pos
  have hm0_le32 : m0 ≤ 32 * N.sqrt := by omega
  refine ⟨modInvNumerator m0, modInvNumerator_reduced hm0_prime, ?_⟩
  intro M K hM hK hMK
  let L0 : ℕ := M / m0
  have hL0_pos : 1 ≤ L0 := Nat.div_pos (hm0_le32.trans hM) hm0_prime.pos
  have hL0R_pos : (0 : ℝ) < L0 := by exact_mod_cast hL0_pos
  have hMR_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hKR_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hM_le_2L0m0 : M ≤ 2 * L0 * m0 := by
    have h1 : M < (L0 + 1) * m0 := by
      have := Nat.lt_mul_div_succ M hm0_prime.pos
      dsimp only [L0]
      nlinarith
    nlinarith
  let w : ℝ := Real.sqrt ((M : ℝ) / (L0 : ℝ))
  have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = (M : ℝ) / (L0 : ℝ) := Real.sq_sqrt (by positivity)
  let α : ℕ → ℂ := fun m => if m0 ∣ m then (w : ℂ) else 0
  let β : ℕ → ℂ := fun _ => 1
  refine ⟨α, β, ?_, ?_, ?_⟩
  · -- Exact L^2 mass of `α` equals `M`
    have hmult_eq : (Icc 1 M).filter (fun m => m0 ∣ m) = (Icc 1 L0).image (fun j => j * m0) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, ⟨j, rfl⟩⟩
        refine ⟨j, ⟨?_, ?_⟩, mul_comm j m0⟩
        · by_contra hj0
          have : j = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hm0_prime.pos).mpr (by linarith)
      · rintro ⟨j, ⟨hj1, hjL0⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hj1 hm0_prime.pos, ?_⟩, ⟨j, mul_comm j m0⟩⟩
        exact (Nat.le_div_iff_mul_le hm0_prime.pos).mp hjL0
    have hcard_mult : ((Icc 1 M).filter (fun m => m0 ∣ m)).card = L0 := by
      rw [hmult_eq, Finset.card_image_of_injective _ (fun j₁ j₂ h =>
        Nat.eq_of_mul_eq_mul_right hm0_prime.pos h), Nat.card_Icc]
      omega
    calc (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2)
        = ∑ m ∈ (Icc 1 M).filter (fun m => m0 ∣ m), w ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl (fun m _ => ?_)
          dsimp only [α]
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
          · simp
      _ = (L0 : ℝ) * w ^ 2 := by rw [sum_const, hcard_mult, nsmul_eq_mul]
      _ = (M : ℝ) := by rw [hw_sq]; field_simp [hL0R_pos.ne']
  · -- Exact L^2 mass of `β` equals `K`
    simp [β, Nat.card_Icc]
  · -- Pointwise lower bound at every `q in band N`, then sum over `band N`
    have hpt : ∀ q ∈ band N,
        ((M : ℝ) * (K : ℝ)) ^ 2 / (256 * Real.sqrt (N : ℝ)) ≤
          ‖bilinearExpSum M K α β ((modInvNumerator m0 q : ℝ) / (q : ℝ))‖ ^ 2 := by
      intro q hq
      obtain ⟨hqIcc, hqPrime, hq4⟩ := mem_filter.mp hq
      have hq_le_Nsqrt : q ≤ N.sqrt := (mem_Icc.mp hqIcc).2
      have hq_lt_m0 : q < m0 := lt_of_le_of_lt hq_le_Nsqrt (by omega)
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqPrime.pos
      have hq_ge_half : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
        have h4R : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hq4
        have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
      obtain ⟨t, ht⟩ := modInvNumerator_mul_congr hm0_prime hqPrime hq_lt_m0
      have hphase_eq (j k : ℕ) :
          ePhase ((((j * m0) * k : ℕ) : ℝ) * ((modInvNumerator m0 q : ℝ) / (q : ℝ))) =
            ePhase (((j * k : ℕ) : ℝ) / (q : ℝ)) := by
        have harg : (((j * m0) * k : ℕ) : ℝ) * ((modInvNumerator m0 q : ℝ) / (q : ℝ)) =
            ((j * k : ℕ) : ℝ) / (q : ℝ) + ((j * k * t : ℕ) : ℝ) := by
          have htR : (modInvNumerator m0 q : ℝ) * (m0 : ℝ) = 1 + (t : ℝ) * (q : ℝ) := by
            exact_mod_cast ht
          push_cast
          field_simp [hq_pos.ne']
          linear_combination ((j : ℝ) * (k : ℝ)) * htR
        rw [harg, ePhase_add, ePhase_nat, mul_one]
      have hbilin_eq :
          bilinearExpSum M K α β ((modInvNumerator m0 q : ℝ) / (q : ℝ)) =
            (w : ℂ) * ∑ j ∈ Icc 1 L0, ∑ k ∈ Icc 1 K, ePhase (((j * k : ℕ) : ℝ) / (q : ℝ)) := by
        unfold bilinearExpSum
        have hfilter :
            (∑ m ∈ Icc 1 M, ∑ k ∈ Icc 1 K,
              α m * β k * ePhase (((m * k : ℕ) : ℝ) * ((modInvNumerator m0 q : ℝ) / (q : ℝ)))) =
            ∑ m ∈ (Icc 1 M).filter (fun m => m0 ∣ m), ∑ k ∈ Icc 1 K,
              (w : ℂ) * ePhase (((m * k : ℕ) : ℝ) * ((modInvNumerator m0 q : ℝ) / (q : ℝ))) := by
          rw [sum_filter]
          refine sum_congr rfl (fun m _ => ?_)
          dsimp only [α, β]
          split_ifs
          · refine sum_congr rfl (fun k _ => by ring)
          · simp
        have hmult_eq : (Icc 1 M).filter (fun m => m0 ∣ m) = (Icc 1 L0).image (fun j => j * m0) := by
          ext m
          simp only [mem_filter, mem_Icc, mem_image]
          constructor
          · rintro ⟨⟨hm1, hmM⟩, ⟨j, rfl⟩⟩
            refine ⟨j, ⟨?_, ?_⟩, mul_comm j m0⟩
            · by_contra hj0
              have hjz : j = 0 := by omega
              subst hjz
              simp at hm1
            · exact (Nat.le_div_iff_mul_le hm0_prime.pos).mpr (by linarith)
          · rintro ⟨j, ⟨hj1, hjL0⟩, rfl⟩
            refine ⟨⟨Nat.mul_pos hj1 hm0_prime.pos, ?_⟩, ⟨j, mul_comm j m0⟩⟩
            exact (Nat.le_div_iff_mul_le hm0_prime.pos).mp hjL0
        rw [hfilter, hmult_eq, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right hm0_prime.pos h), mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        rw [hphase_eq j k]
      have hre_ge (j k : ℕ) (hj : j ∈ Icc 1 L0) (hk : k ∈ Icc 1 K) :
          (1 / 2 : ℝ) ≤ (ePhase (((j * k : ℕ) : ℝ) / (q : ℝ))).re := by
        unfold ePhase
        rw [Complex.exp_ofReal_mul_I_re]
        have hjL : j ≤ L0 := (mem_Icc.mp hj).2
        have hkK : k ≤ K := (mem_Icc.mp hk).2
        have hjk_m0 : j * k * m0 ≤ N := by
          have h1 : j * m0 ≤ M := (Nat.le_div_iff_mul_le hm0_prime.pos).mp hjL
          calc j * k * m0 = (j * m0) * k := by ring
            _ ≤ M * K := Nat.mul_le_mul h1 hkK
            _ ≤ N := hMK
        have hm0_ge_12sqrt : 12 * Real.sqrt (N : ℝ) ≤ (m0 : ℝ) := by
          have hsqrt_lt : Real.sqrt (N : ℝ) < (N.sqrt : ℝ) + 1 :=
            (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt N))
          have hsq4R : (4 : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hsq4
          have hm0R : (16 : ℝ) * (N.sqrt : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0_lo
          linarith
        have hjk_le_q6 : ((j * k : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 6 := by
          rw [div_le_iff₀ hq_pos]
          have h1 : ((j * k : ℕ) : ℝ) * (m0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjk_m0
          have h2 : (12 * Real.sqrt (N : ℝ)) * ((j * k : ℕ) : ℝ) ≤ (N : ℝ) := by
            have := mul_le_mul_of_nonneg_right hm0_ge_12sqrt (Nat.cast_nonneg (j * k))
            linarith
          have hsq := Real.mul_self_sqrt hNpos.le
          have h3 : ((j * k : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 12 := by
            nlinarith [Real.sqrt_nonneg (N : ℝ)]
          linarith
        have harg_lo : 0 ≤ 2 * Real.pi * (((j * k : ℕ) : ℝ) / (q : ℝ)) := by positivity
        have harg_hi : 2 * Real.pi * (((j * k : ℕ) : ℝ) / (q : ℝ)) ≤ Real.pi / 3 := by
          nlinarith [Real.pi_pos]
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi harg_lo (by linarith [Real.pi_pos]) harg_hi
      have hsum_re :
          (1 / 2 : ℝ) * (L0 : ℝ) * (K : ℝ) ≤
            (∑ j ∈ Icc 1 L0, ∑ k ∈ Icc 1 K, ePhase (((j * k : ℕ) : ℝ) / (q : ℝ))).re := by
        rw [Complex.re_sum]
        calc (1 / 2 : ℝ) * (L0 : ℝ) * (K : ℝ)
            = ∑ _j ∈ Icc 1 L0, ∑ _k ∈ Icc 1 K, (1 / 2 : ℝ) := by
              simp [Nat.card_Icc]; ring
          _ ≤ ∑ j ∈ Icc 1 L0, ∑ k ∈ Icc 1 K, (ePhase (((j * k : ℕ) : ℝ) / (q : ℝ))).re :=
              sum_le_sum (fun j hj => sum_le_sum (fun k hk => hre_ge j k hj hk))
          _ = ∑ j ∈ Icc 1 L0, (∑ k ∈ Icc 1 K, ePhase (((j * k : ℕ) : ℝ) / (q : ℝ))).re :=
              sum_congr rfl (fun j _ => (Complex.re_sum _ _).symm)
      have hnorm_ge :
          w * ((1 / 2 : ℝ) * (L0 : ℝ) * (K : ℝ)) ≤
            ‖bilinearExpSum M K α β ((modInvNumerator m0 q : ℝ) / (q : ℝ))‖ := by
        rw [hbilin_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
        exact mul_le_mul_of_nonneg_left (hsum_re.trans (Complex.re_le_norm _)) hw_nonneg
      have hm0_le32R : (m0 : ℝ) ≤ 32 * Real.sqrt (N : ℝ) := by
        have h1 : (m0 : ℝ) ≤ 32 * (N.sqrt : ℝ) := by exact_mod_cast hm0_le32
        linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
      have hM_le_2L0m0R : (M : ℝ) ≤ 2 * (L0 : ℝ) * (m0 : ℝ) := by exact_mod_cast hM_le_2L0m0
      have hL0_lower : (M : ℝ) / (64 * Real.sqrt (N : ℝ)) ≤ (L0 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * (L0 : ℝ) * (m0 : ℝ) ≤ 2 * (L0 : ℝ) * (32 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hm0_le32R (by positivity)
        linarith
      calc ((M : ℝ) * (K : ℝ)) ^ 2 / (256 * Real.sqrt (N : ℝ))
          = (1 / 4 : ℝ) * (M : ℝ) * ((M : ℝ) / (64 * Real.sqrt (N : ℝ))) * (K : ℝ) ^ 2 := by
            field_simp [Real.sqrt_ne_zero'.mpr hNpos]; ring
        _ ≤ (1 / 4 : ℝ) * (M : ℝ) * (L0 : ℝ) * (K : ℝ) ^ 2 := by gcongr
        _ = (w * ((1 / 2 : ℝ) * (L0 : ℝ) * (K : ℝ))) ^ 2 := by
            rw [mul_pow, hw_sq]; field_simp [hL0R_pos.ne']; ring
        _ ≤ ‖bilinearExpSum M K α β ((modInvNumerator m0 q : ℝ) / (q : ℝ))‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnorm_ge 2
    calc ((M : ℝ) * (K : ℝ)) ^ 2 / (1024 * Real.log (N : ℝ))
        = (Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ))) *
            (((M : ℝ) * (K : ℝ)) ^ 2 / (256 * Real.sqrt (N : ℝ))) := by
          field_simp [hlogpos.ne', Real.sqrt_ne_zero'.mpr hNpos]; ring
      _ ≤ ((band N).card : ℝ) * (((M : ℝ) * (K : ℝ)) ^ 2 / (256 * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (hN₁ N hN1) (by positivity)
      _ = ∑ _q ∈ band N, ((M : ℝ) * (K : ℝ)) ^ 2 / (256 * Real.sqrt (N : ℝ)) := by simp
      _ ≤ ∑ q ∈ band N, ‖bilinearExpSum M K α β ((modInvNumerator m0 q : ℝ) / (q : ℝ))‖ ^ 2 :=
          sum_le_sum hpt

/-! ### Discrete Quadratic-Phase Flat-Spectrum Gauss Witness -/

private lemma norm_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  have hx : x = ((x.val : ℕ) : ZMod q) * ((1 : ℕ) : ZMod q) := by
    rw [Nat.cast_one, mul_one, ZMod.natCast_zmod_val]
  rw [hx, Conjectures.Goldbach.MultiplicativeLargeSieve_aux.stdAddChar_mul_eq_Ex]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  have h1 : (ZMod.stdAddChar (-x) : ℂ) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x = 1 := by
    have hns : ((‖(ZMod.stdAddChar x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        star (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
    rw [← hns, norm_stdAddChar, one_pow, Complex.ofReal_one]
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0
    have := norm_stdAddChar x
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

private lemma stdAddChar_ne_one_of_ne_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    (ZMod.stdAddChar a : ℂ) ≠ 1 := by
  intro heq
  have ha_val_pos : 0 < a.val := by
    by_contra h0
    have hz : a.val = 0 := by omega
    apply ha
    rw [← ZMod.natCast_zmod_val a, hz, Nat.cast_zero]
  have ha_val_lt : a.val < q := ZMod.val_lt a
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hex : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (((2 * Real.pi * ((a.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have ha_eq : a = ((a.val : ℕ) : ZMod q) * ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_one, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [ha_eq]
    rw [Conjectures.Goldbach.MultiplicativeLargeSieve_aux.stdAddChar_mul_eq_Ex]
    unfold Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
    congr 1; push_cast; ring
  set θ : ℝ := 2 * Real.pi * ((a.val : ℝ) / (q : ℝ))
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    have : (0 : ℝ) < a.val := by exact_mod_cast ha_val_pos
    positivity
  have hθ2pi : θ < 2 * Real.pi := by
    dsimp only [θ]
    have hlt : (a.val : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_val_lt)
    nlinarith [Real.pi_pos]
  rw [hex] at heq
  have hcos : Real.cos θ = 1 := by
    have := congrArg Complex.re heq
    simpa [Complex.exp_ofReal_mul_I_re] using this
  have hsin : Real.sin θ = 0 := by
    have := congrArg Complex.im heq
    simpa [Complex.exp_ofReal_mul_I_im] using this
  rcases lt_trichotomy θ Real.pi with h1 | h2 | h3
  · exact (Real.sin_pos_of_pos_of_lt_pi hθ0 h1).ne' hsin
  · rw [h2, Real.cos_pi] at hcos; norm_num at hcos
  · have hs : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hs
    linarith

private lemma sum_stdAddChar_mul_eq_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    (∑ w : ZMod q, (ZMod.stdAddChar (a * w) : ℂ)) = 0 := by
  have hshift :
      (ZMod.stdAddChar a : ℂ) * (∑ w : ZMod q, (ZMod.stdAddChar (a * w) : ℂ)) =
        ∑ w : ZMod q, (ZMod.stdAddChar (a * w) : ℂ) := by
    rw [mul_sum]
    calc (∑ w : ZMod q, (ZMod.stdAddChar a : ℂ) * ZMod.stdAddChar (a * w))
        = ∑ w : ZMod q, (ZMod.stdAddChar (a * (w + 1)) : ℂ) := by
          refine sum_congr rfl (fun w _ => ?_)
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
      _ = ∑ w : ZMod q, (ZMod.stdAddChar (a * w) : ℂ) :=
          Finset.sum_equiv (Equiv.addRight (1 : ZMod q)) (by simp) (by simp)
  have hmul : ((ZMod.stdAddChar a : ℂ) - 1) * (∑ w : ZMod q, (ZMod.stdAddChar (a * w) : ℂ)) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (stdAddChar_ne_one_of_ne_zero ha))

/-- Exact flat-spectrum property of quadratic-phase Gauss chirps modulo every odd prime `q`:
for every `c != 0` and every linear frequency `u`, the discrete Fourier transform of the
quadratic phase `v |-> e(c v^2 / q)` has exact squared modulus `q`. -/
theorem quadratic_phase_flat_spectrum {q : ℕ} [NeZero q] (hq : q.Prime) (hodd : q ≠ 2)
    (c u : ZMod q) (hc : c ≠ 0) :
    ‖∑ v : ZMod q, (ZMod.stdAddChar (c * v ^ 2 + u * v) : ℂ)‖ ^ 2 = (q : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hq.ne_one h1
    · exact hodd h2
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← RCLike.star_def]
  rw [star_sum, sum_mul]
  have hinner (w : ZMod q) :
      star (ZMod.stdAddChar (c * w ^ 2 + u * w) : ℂ) *
          (∑ v : ZMod q, (ZMod.stdAddChar (c * v ^ 2 + u * v) : ℂ)) =
        ∑ h : ZMod q, (ZMod.stdAddChar (c * h ^ 2 + u * h) : ℂ) *
          ZMod.stdAddChar ((2 * c * h) * w) := by
    rw [mul_sum, star_stdAddChar]
    calc (∑ v : ZMod q,
            (ZMod.stdAddChar (-(c * w ^ 2 + u * w)) : ℂ) * ZMod.stdAddChar (c * v ^ 2 + u * v))
        = ∑ h : ZMod q,
            (ZMod.stdAddChar (-(c * w ^ 2 + u * w)) : ℂ) *
              ZMod.stdAddChar (c * (w + h) ^ 2 + u * (w + h)) := by
          symm
          exact Finset.sum_equiv (Equiv.addLeft w) (by simp) (by simp)
      _ = ∑ h : ZMod q, (ZMod.stdAddChar (c * h ^ 2 + u * h) : ℂ) *
            ZMod.stdAddChar ((2 * c * h) * w) := by
          refine sum_congr rfl (fun h _ => ?_)
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1; ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hterm (h : ZMod q) :
      (∑ w : ZMod q, (ZMod.stdAddChar (c * h ^ 2 + u * h) : ℂ) *
        ZMod.stdAddChar ((2 * c * h) * w)) = if h = 0 then (q : ℂ) else 0 := by
    rw [← mul_sum]
    by_cases hh : h = 0
    · subst hh
      simp [ZMod.card]
    · have ha : 2 * c * h ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc) hh
      rw [sum_stdAddChar_mul_eq_zero ha, mul_zero]
      simp [hh]
  simp_rw [hterm]
  simp

/-! ## Section 5: Pillar 3 — Cross-Modulus Rational Resonance and Major-Arc Cluster Separation -/

/-- Exact Farey repulsion between any reduced fraction at a prime `q in band N` and any
reduced fraction `b / r` with smaller denominator `1 <= r < q`. -/
theorem band_rational_repulsion {N q a r b : ℕ} (hq : q ∈ band N)
    (ha_cop : a.Coprime q) (hr1 : 1 ≤ r) (hrq : r < q) :
    1 / ((r : ℝ) * Real.sqrt (N : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| := by
  obtain ⟨hqIcc, hqPrime, _⟩ := mem_filter.mp hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqPrime.pos
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast (mem_Icc.mp hqIcc).2).trans
      Real.nat_sqrt_le_real_sqrt
  have hne : (a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ) ≠ 0 := by
    intro h0
    have heq : a * r = b * q := by
      have : (a : ℤ) * (r : ℤ) = (b : ℤ) * (q : ℤ) := sub_eq_zero.mp h0
      exact_mod_cast this
    have hdvd : q ∣ a * r := ⟨b, by linarith⟩
    have hqr : q ∣ r := ha_cop.symm.dvd_of_dvd_mul_left hdvd
    exact Nat.not_dvd_of_pos_of_lt hr1 hrq hqr
  have habs_ge1 : (1 : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ)| := Int.one_le_abs hne
    have h1R : (1 : ℝ) ≤ (|(a : ℤ) * (r : ℤ) - (b : ℤ) * (q : ℤ)| : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using h1R
  have hdiff : (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) =
      ((a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)) / ((r : ℝ) * (q : ℝ)) := by
    field_simp [hq_pos.ne', hr_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hr_pos hq_pos)]
  calc 1 / ((r : ℝ) * Real.sqrt (N : ℝ))
      ≤ 1 / ((r : ℝ) * (q : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hr_pos hq_pos)
          (mul_le_mul_of_nonneg_left hq_le_sqrt hr_pos.le)
    _ ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| / ((r : ℝ) * (q : ℝ)) :=
        div_le_div_of_nonneg_right habs_ge1 (mul_pos hr_pos hq_pos).le

/-- Unconditional major-arc disjointness of `band N`: no reduced fraction at any prime
`q in band N` lies inside any standard major arc `|x - b/r| <= W / (r * N)` with
`1 <= r < sqrt N / 2` and width `W < sqrt N`. -/
theorem band_disjoint_from_major_arcs {N q a r b : ℕ} {W : ℝ}
    (hN : 1 ≤ N) (hq : q ∈ band N) (ha_cop : a.Coprime q)
    (hr1 : 1 ≤ r) (hr_small : (r : ℝ) < Real.sqrt (N : ℝ) / 2)
    (hW : W < Real.sqrt (N : ℝ)) :
    W / ((r : ℝ) * (N : ℝ)) < |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hq4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
  have hq_ge_half : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
    have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hrq : r < q := by
    have : (r : ℝ) < (q : ℝ) := lt_of_lt_of_le hr_small hq_ge_half
    exact_mod_cast this
  have hrep := band_rational_repulsion (b := b) hq ha_cop hr1 hrq
  have hstrict : W / ((r : ℝ) * (N : ℝ)) < 1 / ((r : ℝ) * Real.sqrt (N : ℝ)) := by
    have hid : 1 / ((r : ℝ) * Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) / ((r : ℝ) * (N : ℝ)) := by
      have hsq := Real.mul_self_sqrt hNpos.le
      field_simp [hr_pos.ne', hNpos.ne', Real.sqrt_ne_zero'.mpr hNpos]
      linarith
    rw [hid]
    exact div_lt_div_of_pos_right hW (mul_pos hr_pos hNpos)
  exact lt_of_lt_of_le hstrict hrep

/-- Pairwise `1/N` Farey separation of reduced fractions attached to distinct primes in `band N`. -/
theorem band_distinct_separation {N q₁ q₂ : ℕ} {a : ℕ → ℕ} (ha : reduced a)
    (hq₁ : q₁ ∈ band N) (hq₂ : q₂ ∈ band N) (hne : q₁ ≠ q₂) :
    1 / (N : ℝ) ≤ |(a q₁ : ℝ) / (q₁ : ℝ) - (a q₂ : ℝ) / (q₂ : ℝ)| := by
  obtain ⟨hI₁, hp₁, _⟩ := mem_filter.mp hq₁
  obtain ⟨hI₂, hp₂, _⟩ := mem_filter.mp hq₂
  have hq₁_pos : (0 : ℝ) < q₁ := by exact_mod_cast hp₁.pos
  have hq₂_pos : (0 : ℝ) < q₂ := by exact_mod_cast hp₂.pos
  have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (N : ℝ) := by
    have h1 : q₁ ≤ N.sqrt := (mem_Icc.mp hI₁).2
    have h2 : q₂ ≤ N.sqrt := (mem_Icc.mp hI₂).2
    have hnat : q₁ * q₂ ≤ N := (Nat.mul_le_mul h1 h2).trans (Nat.sqrt_le N)
    exact_mod_cast hnat
  have hcop₁ : (a q₁).Coprime q₁ := (ha q₁ hp₁).2
  have hnum_ne : (a q₁ : ℤ) * (q₂ : ℤ) - (a q₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
    intro h0
    have heq : a q₁ * q₂ = a q₂ * q₁ := by
      have : (a q₁ : ℤ) * (q₂ : ℤ) = (a q₂ : ℤ) * (q₁ : ℤ) := sub_eq_zero.mp h0
      exact_mod_cast this
    have hdvd : q₁ ∣ a q₁ * q₂ := ⟨a q₂, by linarith⟩
    have hq₁q₂ : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left hdvd
    rcases (Nat.dvd_prime hp₂).mp hq₁q₂ with h1 | h2
    · exact hp₁.ne_one h1
    · exact hne h2
  have habs_ge1 : (1 : ℝ) ≤ |(a q₁ : ℝ) * (q₂ : ℝ) - (a q₂ : ℝ) * (q₁ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a q₁ : ℤ) * (q₂ : ℤ) - (a q₂ : ℤ) * (q₁ : ℤ)| := Int.one_le_abs hnum_ne
    have h1R : (1 : ℝ) ≤ (|(a q₁ : ℤ) * (q₂ : ℤ) - (a q₂ : ℤ) * (q₁ : ℤ)| : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using h1R
  have hdiff : (a q₁ : ℝ) / (q₁ : ℝ) - (a q₂ : ℝ) / (q₂ : ℝ) =
      ((a q₁ : ℝ) * (q₂ : ℝ) - (a q₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  calc 1 / (N : ℝ)
      ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hprod_le
    _ ≤ |(a q₁ : ℝ) * (q₂ : ℝ) - (a q₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right habs_ge1 (mul_pos hq₁_pos hq₂_pos).le

/-- Moduli in `band N` whose chosen fraction `a(q)/q` falls within `Delta` of center `x0`. -/
noncomputable def rationalCluster (N : ℕ) (a : ℕ → ℕ) (Δ : ℝ) (x0 : ℝ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q => |(a q : ℝ) / (q : ℝ) - x0| ≤ Δ)

/-- Reduced Farey centers `(r, b)` with `1 <= r <= R`, `b < r`, `gcd(b, r) = 1`. -/
def fareyCenters (R : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 R) ×ˢ (range R)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

theorem fareyCenters_card_le (R : ℕ) : ((fareyCenters R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have hnat : (fareyCenters R).card ≤ R * R := by
    calc (fareyCenters R).card
        ≤ ((Icc 1 R) ×ˢ (range R)).card := card_filter_le _ _
      _ = (Icc 1 R).card * (range R).card := card_product _ _
      _ = R * R := by rw [Nat.card_Icc, card_range, Nat.add_sub_cancel]
  calc ((fareyCenters R).card : ℝ)
      ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (R : ℝ) ^ 2 := by push_cast; ring

/-- Pairwise disjointness of small-denominator rational clusters whenever `2 * Delta * R^2 < 1`. -/
theorem rational_clusters_pairwise_disjoint {N R : ℕ} {a : ℕ → ℕ} {Δ : ℝ}
    (hΔ : 2 * Δ * (R : ℝ) ^ 2 < 1)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ fareyCenters R) (hp₂ : p₂ ∈ fareyCenters R) (hne : p₁ ≠ p₂) :
    Disjoint (rationalCluster N a Δ ((p₁.2 : ℝ) / (p₁.1 : ℝ)))
      (rationalCluster N a Δ ((p₂.2 : ℝ) / (p₂.1 : ℝ))) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  have h1 : |(a q : ℝ) / (q : ℝ) - (p₁.2 : ℝ) / (p₁.1 : ℝ)| ≤ Δ := (mem_filter.mp hq₁).2
  have h2 : |(a q : ℝ) / (q : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ Δ := (mem_filter.mp hq₂).2
  obtain ⟨hprod₁, hlt₁, hcop₁⟩ := mem_filter.mp hp₁
  obtain ⟨hprod₂, hlt₂, hcop₂⟩ := mem_filter.mp hp₂
  obtain ⟨hr₁_lo, hr₁_hi⟩ := mem_Icc.mp (mem_product.mp hprod₁).1
  obtain ⟨hr₂_lo, hr₂_hi⟩ := mem_Icc.mp (mem_product.mp hprod₂).1
  have hr₁_pos : (0 : ℝ) < p₁.1 := by exact_mod_cast hr₁_lo
  have hr₂_pos : (0 : ℝ) < p₂.1 := by exact_mod_cast hr₂_lo
  have hfrac_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) ≠ 0 := by
    intro h0
    have heq : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by
      have : (p₁.2 : ℤ) * (p₂.1 : ℤ) = (p₂.2 : ℤ) * (p₁.1 : ℤ) := sub_eq_zero.mp h0
      exact_mod_cast this
    have hd1 : p₁.1 ∣ p₂.1 := hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hd2 : p₂.1 ∣ p₁.1 := hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hr_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hb_eq : p₁.2 = p₂.2 := by
      rw [hr_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right (by omega) heq
    exact hne (Prod.ext hr_eq hb_eq)
  have hsep : 1 / ((R : ℝ) ^ 2) ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
    have habs_ge1 : (1 : ℝ) ≤ |(p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)| := by
      have h1z : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| :=
        Int.one_le_abs hfrac_ne
      have h1R : (1 : ℝ) ≤ (|(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| : ℝ) := by
        exact_mod_cast h1z
      simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using h1R
    have hdiff : (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) =
        ((p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hr₁_pos hr₂_pos)]
    have hprod_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (R : ℝ) ^ 2 := by
      have h1R : (p₁.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr₁_hi
      have h2R : (p₂.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr₂_hi
      nlinarith
    calc 1 / (R : ℝ) ^ 2
        ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hr₁_pos hr₂_pos) hprod_le
      _ ≤ |(p₁.2 : ℝ) * (p₂.1 : ℝ) - (p₂.2 : ℝ) * (p₁.1 : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          div_le_div_of_nonneg_right habs_ge1 (mul_pos hr₁_pos hr₂_pos).le
  have htri : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ 2 * Δ := by
    have hrew : (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) =
        ((a q : ℝ) / (q : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)) -
        ((a q : ℝ) / (q : ℝ) - (p₁.2 : ℝ) / (p₁.1 : ℝ)) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have hRpos : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr₁_lo.trans hr₁_hi
    positivity
  have h1le : 1 ≤ 2 * Δ * (R : ℝ) ^ 2 := by
    have := (div_le_iff₀ hRpos).mp (hsep.trans htri)
    linarith
  linarith

/-- Packing bound from `1/N`-separation: any `Delta`-ball around any real center `x0`
contains at most `2 * Delta * N + 1` primes of `band N`. -/
theorem band_cluster_packing {N : ℕ} {a : ℕ → ℕ} {Δ : ℝ} (hN : 1 ≤ N) (ha : reduced a)
    (hΔ : 0 ≤ Δ) (x0 : ℝ) :
    ((rationalCluster N a Δ x0).card : ℝ) ≤ 2 * Δ * (N : ℝ) + 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let bucket (q : ℕ) : ℕ := ⌊((a q : ℝ) / (q : ℝ) - (x0 - Δ)) * (N : ℝ)⌋₊
  let C := rationalCluster N a Δ x0
  have hmaps : ∀ q ∈ C, bucket q ∈ Icc 0 ⌊2 * Δ * (N : ℝ)⌋₊ := by
    intro q hq
    have hdist : |(a q : ℝ) / (q : ℝ) - x0| ≤ Δ := (mem_filter.mp hq).2
    have hhi : ((a q : ℝ) / (q : ℝ) - (x0 - Δ)) * (N : ℝ) ≤ 2 * Δ * (N : ℝ) := by
      have : (a q : ℝ) / (q : ℝ) - x0 ≤ Δ := (abs_le.mp hdist).2
      nlinarith
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hhi⟩
  have hinj : Set.InjOn bucket (C : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hq₁B : q₁ ∈ band N := (mem_filter.mp hq₁).1
    have hq₂B : q₂ ∈ band N := (mem_filter.mp hq₂).1
    have hd₁ : 0 ≤ ((a q₁ : ℝ) / (q₁ : ℝ) - (x0 - Δ)) * (N : ℝ) := by
      have := (abs_le.mp (mem_filter.mp hq₁).2).1
      nlinarith
    have hd₂ : 0 ≤ ((a q₂ : ℝ) / (q₂ : ℝ) - (x0 - Δ)) * (N : ℝ) := by
      have := (abs_le.mp (mem_filter.mp hq₂).2).1
      nlinarith
    have hfl₁_lo : (bucket q₁ : ℝ) ≤ ((a q₁ : ℝ) / (q₁ : ℝ) - (x0 - Δ)) * (N : ℝ) :=
      Nat.floor_le hd₁
    have hfl₁_hi : ((a q₁ : ℝ) / (q₁ : ℝ) - (x0 - Δ)) * (N : ℝ) < (bucket q₁ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl₂_lo : (bucket q₂ : ℝ) ≤ ((a q₂ : ℝ) / (q₂ : ℝ) - (x0 - Δ)) * (N : ℝ) :=
      Nat.floor_le hd₂
    have hfl₂_hi : ((a q₂ : ℝ) / (q₂ : ℝ) - (x0 - Δ)) * (N : ℝ) < (bucket q₂ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hbuckR : (bucket q₁ : ℝ) = (bucket q₂ : ℝ) := by exact_mod_cast heq
    have hlt1 : |((a q₁ : ℝ) / (q₁ : ℝ) - (a q₂ : ℝ) / (q₂ : ℝ)) * (N : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hsep := band_distinct_separation ha hq₁B hq₂B hne
    have hge1 : 1 ≤ |((a q₁ : ℝ) / (q₁ : ℝ) - (a q₂ : ℝ) / (q₂ : ℝ)) * (N : ℝ)| := by
      rw [abs_mul, abs_of_pos hNpos]
      exact (div_le_iff₀ hNpos).mp hsep
    linarith
  have hcard_le : C.card ≤ (Icc 0 ⌊2 * Δ * (N : ℝ)⌋₊).card :=
    Finset.card_le_card_of_injOn bucket hmaps hinj
  have hcardR : (C.card : ℝ) ≤ (⌊2 * Δ * (N : ℝ)⌋₊ : ℝ) + 1 := by
    have : C.card ≤ ⌊2 * Δ * (N : ℝ)⌋₊ + 1 := by
      simpa [Nat.card_Icc] using hcard_le
    exact_mod_cast this
  exact hcardR.trans (by linarith [Nat.floor_le (show 0 ≤ 2 * Δ * (N : ℝ) by positivity)])

/-- General sparse-subset elimination on `band N` via `Task4251c7d2ab587801b0b6fa1b`:
any subset `S ⊆ band N` of cardinality at most `N^(19/60)` contributes at most
`N^(23/12 + delta)` to `energy N a mangoldt` unconditionally. -/
theorem sparse_band_subset_energy_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      ∀ S : Finset ℕ, S ⊆ band N → (S.card : ℝ) ≤ (N : ℝ) ^ (19 / 60 : ℝ) →
        (∑ q ∈ S, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  obtain ⟨K, hK⟩ := Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b (δ / 2) (by positivity)
  refine ⟨K, ?_⟩
  intro N hKN hN2 a ha S hS hcard
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpt : ∀ q ∈ S, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((N : ℝ) ^ (4 / 5 + δ / 2 : ℝ)) ^ 2 := by
    intro q hq
    obtain ⟨hIcc, hqPrime, hq4⟩ := mem_filter.mp (hS hq)
    have hq_sq : q ^ 2 ≤ N := by
      simpa [sq] using Nat.le_sqrt.mp (mem_Icc.mp hIcc).2
    obtain ⟨hlt, hcop⟩ := ha q hqPrime
    have hbound := hK N q (a q) hKN hN2 hqPrime hq_sq hq4 hlt hcop ((a q : ℝ) / (q : ℝ)) (by
      rw [sub_self, abs_zero]; positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hexp : (N : ℝ) ^ (19 / 60 : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 2 : ℝ)) ^ 2 =
      (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos]
    congr 1; ring
  calc (∑ q ∈ S, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2)
      ≤ ∑ _q ∈ S, ((N : ℝ) ^ (4 / 5 + δ / 2 : ℝ)) ^ 2 := sum_le_sum hpt
    _ = (S.card : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 2 : ℝ)) ^ 2 := by simp
    _ ≤ (N : ℝ) ^ (19 / 60 : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 2 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp

/-- Unconditional elimination of sparse resonant cluster unions: any family of centers
whose total packing count `|Centers| * (2 * Delta * N + 1) <= N^(19/60)` contributes at most
`N^(23/12 + delta)` to `energy N a mangoldt`. -/
theorem sparse_cluster_union_elimination (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      ∀ (Centers : Finset ℝ) (Δ : ℝ), 0 ≤ Δ →
        (Centers.card : ℝ) * (2 * Δ * (N : ℝ) + 1) ≤ (N : ℝ) ^ (19 / 60 : ℝ) →
        (∑ q ∈ Centers.biUnion (fun x => rationalCluster N a Δ x),
            ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  classical
  obtain ⟨K, hK⟩ := sparse_band_subset_energy_eventually δ hδ
  refine ⟨K, ?_⟩
  intro N hKN hN2 a ha Centers Δ hΔ hbudget
  have hsub : Centers.biUnion (fun x => rationalCluster N a Δ x) ⊆ band N := by
    intro q hq
    obtain ⟨x, _, hqx⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hqx).1
  have hcard : ((Centers.biUnion (fun x => rationalCluster N a Δ x)).card : ℝ) ≤
      (N : ℝ) ^ (19 / 60 : ℝ) := by
    have h1 : (Centers.biUnion (fun x => rationalCluster N a Δ x)).card ≤
        ∑ x ∈ Centers, (rationalCluster N a Δ x).card := card_biUnion_le
    have h1R : ((Centers.biUnion (fun x => rationalCluster N a Δ x)).card : ℝ) ≤
        ∑ x ∈ Centers, ((rationalCluster N a Δ x).card : ℝ) := by exact_mod_cast h1
    calc ((Centers.biUnion (fun x => rationalCluster N a Δ x)).card : ℝ)
        ≤ ∑ x ∈ Centers, ((rationalCluster N a Δ x).card : ℝ) := h1R
      _ ≤ ∑ _x ∈ Centers, (2 * Δ * (N : ℝ) + 1) :=
          sum_le_sum (fun x _ => band_cluster_packing (by omega) ha hΔ x)
      _ = (Centers.card : ℝ) * (2 * Δ * (N : ℝ) + 1) := by simp; ring
      _ ≤ (N : ℝ) ^ (19 / 60 : ℝ) := hbudget
  exact hK N hKN hN2 a ha _ hsub hcard

/-- Moduli in `lowBand N` resonant with some reduced Farey center `b/r` (`r <= R`) within `Delta`. -/
noncomputable def resonantLowBand (N R : ℕ) (a : ℕ → ℕ) (Δ : ℝ) : Finset ℕ := by
  classical
  exact (GoldbachVaughanProgress.lowBand N).filter (fun q =>
    ∃ p ∈ fareyCenters R, |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)| ≤ Δ)

/-- Moduli in `lowBand N` strictly repelled by `> Delta` from all reduced `b/r` (`r <= R`). -/
noncomputable def nonResonantLowBand (N R : ℕ) (a : ℕ → ℕ) (Δ : ℝ) : Finset ℕ := by
  classical
  exact (GoldbachVaughanProgress.lowBand N).filter (fun q =>
    ∀ p ∈ fareyCenters R, Δ < |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)|)

/-- Exact disjoint-cluster energy decomposition of `resonantLowBand` whenever `2 * Delta * R^2 < 1`. -/
theorem resonantLowBand_energy_eq_cluster_sum (N R : ℕ) (a : ℕ → ℕ) (Δ : ℝ)
    (hΔ : 2 * Δ * (R : ℝ) ^ 2 < 1) :
    (∑ q ∈ resonantLowBand N R a Δ, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) =
      ∑ p ∈ fareyCenters R,
        ∑ q ∈ (GoldbachVaughanProgress.lowBand N).filter
          (fun q => |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)| ≤ Δ),
          ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2 := by
  classical
  have hbi : resonantLowBand N R a Δ =
      (fareyCenters R).biUnion (fun p =>
        (GoldbachVaughanProgress.lowBand N).filter
          (fun q => |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)| ≤ Δ)) := by
    ext q
    simp only [resonantLowBand, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hq, p, hp, hdist⟩; exact ⟨p, hp, hq, hdist⟩
    · rintro ⟨p, hp, hq, hdist⟩; exact ⟨hq, p, hp, hdist⟩
  rw [hbi]
  refine Finset.sum_biUnion (fun p₁ hp₁ p₂ hp₂ hne => ?_)
  have hdisj := rational_clusters_pairwise_disjoint (N := N) (a := a) hΔ hp₁ hp₂ hne
  refine Disjoint.mono ?_ ?_ hdisj
  · intro q hq
    obtain ⟨hqL, hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hqL).1, hd⟩
  · intro q hq
    obtain ⟨hqL, hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hqL).1, hd⟩

/-- Lossless resonance-splitting equivalence for `L-goldbach-worst-numerator-quadratic-mean`:
for any denominator cutoff schedule `R(N)` and radius schedule `Delta(N)` with
`2 * Delta(N) * R(N)^2 < 1`, the frozen target is equivalent to bounding both the
pairwise-disjoint Farey resonant clusters in `lowBand N` and the minor-arc-repelled
`nonResonantLowBand N`. -/
theorem lowBand_resonance_split_iff (R : ℕ → ℕ) (Δ : ℕ → ℝ)
    (hsep : ∀ N : ℕ, 2 * Δ N * (R N : ℝ) ^ 2 < 1) :
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a → energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)) ↔
    ((∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ p ∈ fareyCenters (R N),
          ∑ q ∈ (GoldbachVaughanProgress.lowBand N).filter
            (fun q => |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)| ≤ Δ N),
            ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) ∧
     (∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ nonResonantLowBand N (R N) a (Δ N),
            ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ))) := by
  classical
  have hlow_split (N : ℕ) (a : ℕ → ℕ) :
      (∑ q ∈ GoldbachVaughanProgress.lowBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) =
        (∑ q ∈ resonantLowBand N (R N) a (Δ N), ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
        (∑ q ∈ nonResonantLowBand N (R N) a (Δ N), ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) := by
    have hunion : GoldbachVaughanProgress.lowBand N =
        resonantLowBand N (R N) a (Δ N) ∪ nonResonantLowBand N (R N) a (Δ N) := by
      ext q
      simp only [resonantLowBand, nonResonantLowBand, mem_union, mem_filter]
      constructor
      · intro hq
        by_cases hex : ∃ p ∈ fareyCenters (R N), |(a q : ℝ) / (q : ℝ) - (p.2 : ℝ) / (p.1 : ℝ)| ≤ Δ N
        · exact Or.inl ⟨hq, hex⟩
        · push Not at hex
          exact Or.inr ⟨hq, hex⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hdisj : Disjoint (resonantLowBand N (R N) a (Δ N))
        (nonResonantLowBand N (R N) a (Δ N)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, p, hp, hle⟩ := mem_filter.mp h1
      have hgt := (mem_filter.mp h2).2 p hp
      linarith
    conv_lhs => rw [hunion]
    exact sum_union hdisj
  constructor
  · intro htarget
    constructor
    · intro δ hδ
      obtain ⟨N₀, hN₀⟩ := htarget δ hδ
      refine ⟨N₀, fun N hN hN2 a ha => ?_⟩
      rw [← resonantLowBand_energy_eq_cluster_sum N (R N) a (Δ N) (hsep N)]
      have hsub : resonantLowBand N (R N) a (Δ N) ⊆ band N :=
        fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
        (hN₀ N hN hN2 a ha)
    · intro δ hδ
      obtain ⟨N₀, hN₀⟩ := htarget δ hδ
      refine ⟨N₀, fun N hN hN2 a ha => ?_⟩
      have hsub : nonResonantLowBand N (R N) a (Δ N) ⊆ band N :=
        fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
        (hN₀ N hN hN2 a ha)
  · rintro ⟨hres, hnon⟩ η hη
    obtain ⟨K₁, hK₁⟩ := hres (η / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := hnon (η / 2) (by positivity)
    obtain ⟨K₃, hK₃⟩ := Conjectures.Cuts.Task62d5ff312e34770dc228a989 η hη
    obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop (show 0 < η / 2 by positivity)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ K₄), ?_⟩
    intro N hN hN2 a ha
    have hN1 : K₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
    have hN2' : K₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
    have hN3 : K₃ ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
    have hN4 : K₄ ≤ N := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hband_split :
        energy N a mangoldt =
          (∑ q ∈ GoldbachVaughanProgress.lowBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
          (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) := by
      unfold energy
      have hu : band N = GoldbachVaughanProgress.lowBand N ∪ GoldbachVaughanProgress.hiBand N := by
        ext q
        simp only [GoldbachVaughanProgress.lowBand, GoldbachVaughanProgress.hiBand,
          GoldbachVaughanProgress.band, band, mem_union, mem_filter]
        constructor
        · intro hq
          by_cases hlt : GoldbachVaughanProgress.largeNumCount N q < (N : ℝ) ^ (11 / 60 : ℝ)
          · exact Or.inl ⟨hq, hlt⟩
          · exact Or.inr ⟨hq, not_lt.mp hlt⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hd : Disjoint (GoldbachVaughanProgress.lowBand N) (GoldbachVaughanProgress.hiBand N) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have hlt := (mem_filter.mp h1).2
        have hge := (mem_filter.mp h2).2
        linarith
      conv_lhs => rw [hu]
      exact sum_union hd
    have hhi_bound :
        (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 :=
      hK₃ N hN3 hN2 a ha
    have hres_bound :
        (∑ q ∈ resonantLowBand N (R N) a (Δ N), ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) := by
      rw [resonantLowBand_energy_eq_cluster_sum N (R N) a (Δ N) (hsep N)]
      exact hK₁ N hN1 hN2 a ha
    have hnon_bound := hK₂ N hN2' hN2 a ha
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (η / 2) := hK₄ N hN4
    have hscale : 2 * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 := by
      have hmul : 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) ≤
          (N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hNpos.le _)
      have hadd : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) =
          (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      linarith
    linarith [hband_split, hlow_split N a, hhi_bound, hres_bound, hnon_bound, hscale]

/-- Unconditional sparse-resonance elimination equivalence: whenever
`R(N)^2 * (2 * Delta(N) * N + 1) <= N^(19/60)`, the entire resonant Farey-cluster
contribution is eliminated unconditionally, reducing the frozen target losslessly to
`nonResonantLowBand N (R N) a (Delta N)`. -/
theorem lowBand_sparse_resonance_elim_iff (R : ℕ → ℕ) (Δ : ℕ → ℝ)
    (hΔ0 : ∀ N : ℕ, 0 ≤ Δ N)
    (hsep : ∀ N : ℕ, 2 * Δ N * (R N : ℝ) ^ 2 < 1)
    (hbudget : ∀ N : ℕ, 2 ≤ N →
      (R N : ℝ) ^ 2 * (2 * Δ N * (N : ℝ) + 1) ≤ (N : ℝ) ^ (19 / 60 : ℝ)) :
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a → energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ nonResonantLowBand N (R N) a (Δ N),
            ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  rw [lowBand_resonance_split_iff R Δ hsep]
  refine ⟨fun h => h.2, fun hnon => ⟨?_, hnon⟩⟩
  intro δ hδ
  obtain ⟨K, hK⟩ := sparse_band_subset_energy_eventually δ hδ
  refine ⟨K, ?_⟩
  intro N hKN hN2 a ha
  rw [← resonantLowBand_energy_eq_cluster_sum N (R N) a (Δ N) (hsep N)]
  have hsub : resonantLowBand N (R N) a (Δ N) ⊆ band N :=
    fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have hsub_bi : resonantLowBand N (R N) a (Δ N) ⊆
      (fareyCenters (R N)).biUnion (fun p => rationalCluster N a (Δ N) ((p.2 : ℝ) / (p.1 : ℝ))) := by
    intro q hq
    obtain ⟨hqL, p, hp, hdist⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨(mem_filter.mp hqL).1, hdist⟩⟩
  have hcard : ((resonantLowBand N (R N) a (Δ N)).card : ℝ) ≤ (N : ℝ) ^ (19 / 60 : ℝ) := by
    have h1 : (resonantLowBand N (R N) a (Δ N)).card ≤
        ∑ p ∈ fareyCenters (R N), (rationalCluster N a (Δ N) ((p.2 : ℝ) / (p.1 : ℝ))).card :=
      (card_le_card hsub_bi).trans card_biUnion_le
    have h1R : ((resonantLowBand N (R N) a (Δ N)).card : ℝ) ≤
        ∑ p ∈ fareyCenters (R N), ((rationalCluster N a (Δ N) ((p.2 : ℝ) / (p.1 : ℝ))).card : ℝ) := by
      exact_mod_cast h1
    calc ((resonantLowBand N (R N) a (Δ N)).card : ℝ)
        ≤ ∑ p ∈ fareyCenters (R N), ((rationalCluster N a (Δ N) ((p.2 : ℝ) / (p.1 : ℝ))).card : ℝ) := h1R
      _ ≤ ∑ _p ∈ fareyCenters (R N), (2 * Δ N * (N : ℝ) + 1) :=
          sum_le_sum (fun p _ => band_cluster_packing (by omega) ha (hΔ0 N) _)
      _ = ((fareyCenters (R N)).card : ℝ) * (2 * Δ N * (N : ℝ) + 1) := by simp; ring
      _ ≤ (R N : ℝ) ^ 2 * (2 * Δ N * (N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (fareyCenters_card_le (R N)) (by have := hΔ0 N; positivity)
      _ ≤ (N : ℝ) ^ (19 / 60 : ℝ) := hbudget N hN2
  exact hK N hKN hN2 a ha _ hsub hcard

/-! ## Section 6: Pillar 4 — Phase-Preserving Linear Gauss-Sum Character Bridge and Polylog Diagonal -/

section CharacterBridge

open Conjectures.Goldbach.MultiplicativeLargeSieve_aux

noncomputable local instance (q : ℕ) : Fintype (ZMod q)ˣ := unitFintype q

/-- Multiples-of-`q` contribution to `expSum N c (a/q)`. -/
def divisiblePart (N q : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (range N).filter (fun m => q ∣ m), c m

/-- All nonprincipal Dirichlet characters modulo `q`. -/
noncomputable def nonprincipalChars (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ => χ ≠ 1)

private lemma mem_nonprincipalChars {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalChars q ↔ χ ≠ 1 := by
  classical
  simp [nonprincipalChars]

/-- Phase-preserving linear Gauss-sum character piece over a subset `E` of characters modulo `q`. -/
noncomputable def linearCharPiece (N q a : ℕ) (c : ℕ → ℂ)
    (E : Finset (DirichletCharacter ℂ q)) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    (∑ χ ∈ E, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ) / (q.totient : ℂ)

private lemma linearCharPiece_eq {N q a : ℕ} [NeZero q] (c : ℕ → ℂ)
    (E : Finset (DirichletCharacter ℂ q)) :
    linearCharPiece N q a c E =
      (∑ χ ∈ E, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ) /
        (q.totient : ℂ) := by
  simp [linearCharPiece, NeZero.ne q]

/-- Prime moduli in `band N` with low prime denominator energy `< N^(101/60)`. -/
noncomputable def lowEnergyPrimeBand (N : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q => denominatorEnergy N q primeWeight < (N : ℝ) ^ (101 / 60 : ℝ))

/-- Prime moduli in `band N` with high prime denominator energy `>= N^(101/60)`. -/
noncomputable def highEnergyPrimeBand (N : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q => (N : ℝ) ^ (101 / 60 : ℝ) ≤ denominatorEnergy N q primeWeight)

/-- Nonprincipal characters modulo `q` whose prime character sum exceeds `N^(19/30)`. -/
noncomputable def largePrimeChars (N q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact (nonprincipalChars q).filter (fun χ => (N : ℝ) ^ (19 / 30 : ℝ) < ‖charSum primeWeight 0 N q χ‖)

/-- Nonprincipal characters modulo `q` whose prime character sum is at most `N^(19/30)`. -/
noncomputable def smallPrimeChars (N q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact (nonprincipalChars q).filter (fun χ => ‖charSum primeWeight 0 N q χ‖ ≤ (N : ℝ) ^ (19 / 30 : ℝ))

private lemma prime_isPrimitive_of_ne_one {q : ℕ} (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rcases (Nat.dvd_prime hq).mp χ.conductor_dvd_level with h | h
  · exact (hχ (χ.eq_one_iff_conductor_eq_one.mpr h)).elim
  · exact h

private lemma addSum_eq_expSum {N q : ℕ} [NeZero q] (c : ℕ → ℂ) (u : (ZMod q)ˣ) :
    addSum c 0 N q u = expSum N c ((u.val.val : ℝ) / (q : ℝ)) := by
  rw [addSum_eq_Ex]
  unfold expSum Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
  rw [Nat.zero_add, Nat.Ico_zero_eq_range]
  refine sum_congr rfl (fun k _ => ?_)
  congr 2; push_cast; ring

private lemma sum_units_stdAddChar_prime {q : ℕ} [NeZero q] (hq : q.Prime) (m : ℕ) :
    (∑ u : (ZMod q)ˣ, (ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) : ℂ)) =
      if q ∣ m then (q.totient : ℂ) else -1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  by_cases hdvd : q ∣ m
  · have hm0 : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hdvd
    simp only [hdvd, ↓reduceIte, hm0, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  · have hm_ne : (m : ZMod q) ≠ 0 := fun h => hdvd ((ZMod.natCast_eq_zero_iff m q).mp h)
    have hfull : (∑ x : ZMod q, (ZMod.stdAddChar ((m : ZMod q) * x) : ℂ)) = 0 :=
      sum_stdAddChar_mul_eq_zero hm_ne
    have hsplit : (∑ x : ZMod q, (ZMod.stdAddChar ((m : ZMod q) * x) : ℂ)) =
        (ZMod.stdAddChar ((m : ZMod q) * 0) : ℂ) +
        ∑ u : (ZMod q)ˣ, (ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod q))]
      congr 1
      symm
      refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q)) ?_ ?_ ?_ ?_
      · intro u _
        exact mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩
      · intro u _ v _ huv
        exact Units.ext huv
      · intro x hx
        have hx0 : x ≠ 0 := (mem_erase.mp hx).1
        exact ⟨Units.mk0 x hx0, mem_univ _, rfl⟩
      · intro _ _
        rfl
    have h0 : (ZMod.stdAddChar ((m : ZMod q) * 0) : ℂ) = 1 := by simp
    simp only [hdvd, ↓reduceIte]
    linear_combination hfull - hsplit - h0

private lemma unitCharSum_principal_prime {N q : ℕ} [NeZero q] (hq : q.Prime) (c : ℕ → ℂ) :
    unitCharSum (addSum c 0 N q) (1 : DirichletCharacter ℂ q) =
      (q.totient : ℂ) * divisiblePart N q c - charSum c 0 N q 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  unfold unitCharSum addSum
  have h1 : (∑ u : (ZMod q)ˣ,
      (∑ k ∈ Ico 0 (0 + N), c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) *
        (1 : DirichletCharacter ℂ q) (u : ZMod q)) =
      ∑ k ∈ range N, c k * ∑ u : (ZMod q)ˣ, (ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) : ℂ) := by
    have hdrop : ∀ u : (ZMod q)ˣ,
        (∑ k ∈ Ico 0 (0 + N), c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) *
          (1 : DirichletCharacter ℂ q) (u : ZMod q) =
        ∑ k ∈ range N, c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) := by
      intro u
      rw [MulChar.one_apply u.isUnit, mul_one, Nat.zero_add, Nat.Ico_zero_eq_range]
    simp_rw [hdrop]
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun k _ => (mul_sum ..).symm)
  rw [h1]
  have hterm (k : ℕ) :
      c k * ∑ u : (ZMod q)ˣ, (ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) : ℂ) =
        (if q ∣ k then (q.totient : ℂ) * c k else 0) - c k * (1 : DirichletCharacter ℂ q) (k : ZMod q) := by
    rw [sum_units_stdAddChar_prime hq k]
    by_cases hdvd : q ∣ k
    · have hk0 : (k : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff k q).mpr hdvd
      have hnonunit : ¬ IsUnit (0 : ZMod q) := not_isUnit_zero
      simp only [hdvd, ↓reduceIte, hk0, MulChar.map_nonunit _ hnonunit, mul_zero, sub_zero]
      ring
    · have hk_ne : (k : ZMod q) ≠ 0 := fun h => hdvd ((ZMod.natCast_eq_zero_iff k q).mp h)
      have hunit : IsUnit (k : ZMod q) := isUnit_iff_ne_zero.mpr hk_ne
      simp only [hdvd, ↓reduceIte, MulChar.one_apply hunit, mul_one, zero_sub]
      ring
  simp_rw [hterm]
  rw [sum_sub_distrib, ← sum_filter, ← mul_sum]
  unfold divisiblePart charSum
  rw [Nat.zero_add, Nat.Ico_zero_eq_range]

/-- Exact phase-preserving linear Gauss-sum character expansion of `expSum N c (a/q)`
for any prime modulus `q`, reduced numerator `a`, and arbitrary weight `c`. -/
theorem expSum_eq_gauss_char_decomp {N q a : ℕ} (hq : q.Prime) (ha_lt : a < q)
    (ha_cop : a.Coprime q) (c : ℕ → ℂ) :
    expSum N c ((a : ℝ) / (q : ℝ)) =
      divisiblePart N q c - charSum c 0 N q 1 / (q.totient : ℂ) +
        linearCharPiece N q a c (nonprincipalChars q) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha_cop
  have hu_coe : (u : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha_cop
  have hu_val : u.val.val = a := by
    rw [hu_coe, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq.pos).ne'
  have hinv_orth :
      (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * unitCharSum (addSum c 0 N q) χ⁻¹) =
        (q.totient : ℂ) * addSum c 0 N q u := by
    unfold unitCharSum
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    have hinner (v : (ZMod q)ˣ) :
        (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * (addSum c 0 N q v * χ⁻¹ (v : ZMod q))) =
          addSum c 0 N q v * (if v = u then (q.totient : ℂ) else 0) := by
      rw [← charOrthUnits v u, mul_sum]
      refine sum_congr rfl (fun χ _ => ?_)
      rw [star_char_unit]
      have hchi_inv : χ⁻¹ (v : ZMod q) = χ ((v : ZMod q)⁻¹) := by
        rw [← star_char_unit, MulChar.star_apply']
      rw [hchi_inv]
      ring
    simp_rw [hinner]
    simp [mul_ite]
    ring
  have hsplit_univ :
      (Finset.univ : Finset (DirichletCharacter ℂ q)) = insert 1 (nonprincipalChars q) := by
    ext χ
    simp only [mem_univ, mem_insert, mem_nonprincipalChars, true_iff]
    exact eq_or_ne χ 1
  have hnot_mem : (1 : DirichletCharacter ℂ q) ∉ nonprincipalChars q := by
    simp [mem_nonprincipalChars]
  rw [hsplit_univ, sum_insert hnot_mem] at hinv_orth
  have hprin :
      (1 : DirichletCharacter ℂ q) (u : ZMod q) * unitCharSum (addSum c 0 N q) (1 : DirichletCharacter ℂ q)⁻¹ =
        (q.totient : ℂ) * divisiblePart N q c - charSum c 0 N q 1 := by
    rw [MulChar.one_apply u.isUnit, one_mul, inv_one, unitCharSum_principal_prime hq c]
  have hnonprin :
      (∑ χ ∈ nonprincipalChars q, χ (u : ZMod q) * unitCharSum (addSum c 0 N q) χ⁻¹) =
        ∑ χ ∈ nonprincipalChars q,
          χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ := by
    refine sum_congr rfl (fun χ hχ => ?_)
    have hprim : χ.IsPrimitive := prime_isPrimitive_of_ne_one hq (mem_nonprincipalChars.mp hχ)
    rw [← gauss_mul_charSum hprim c 0 N, hu_coe]
    ring
  rw [hprin, hnonprin] at hinv_orth
  have hexp_eq : addSum c 0 N q u = expSum N c ((a : ℝ) / (q : ℝ)) := by
    rw [addSum_eq_expSum, hu_val]
  rw [hexp_eq] at hinv_orth
  rw [linearCharPiece_eq]
  apply mul_left_cancel₀ hphi_ne
  rw [← hinv_orth]
  field_simp [hphi_ne]

/-- Exact per-modulus Parseval identity linking `denominatorEnergy N q c` to the principal
character term and the nonprincipal character sums `T(N, q, chi)`. -/
theorem denominatorEnergy_eq_principal_add_nonprincipal_chars {N q : ℕ} (hq : q.Prime)
    (c : ℕ → ℂ) :
    (q.totient : ℝ) * denominatorEnergy N q c =
      ‖(q.totient : ℂ) * divisiblePart N q c - charSum c 0 N q 1‖ ^ 2 +
        (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hparseval := charParseval_normSq (n := q) (addSum c 0 N q)
  have hrhs : (∑ u : (ZMod q)ˣ, ‖addSum c 0 N q u‖ ^ 2) = denominatorEnergy N q c := by
    have h1 : ∀ u : (ZMod q)ˣ, ‖addSum c 0 N q u‖ ^ 2 =
        ‖expSum N c ((u.val.val : ℝ) / (q : ℝ))‖ ^ 2 := fun u => by rw [addSum_eq_expSum]
    simp_rw [h1]
    exact sum_units_val q (fun b => ‖expSum N c ((b : ℝ) / (q : ℝ))‖ ^ 2)
  rw [hrhs] at hparseval
  have hsplit_univ :
      (Finset.univ : Finset (DirichletCharacter ℂ q)) = insert 1 (nonprincipalChars q) := by
    ext χ
    simp only [mem_univ, mem_insert, mem_nonprincipalChars, true_iff]
    exact eq_or_ne χ 1
  have hnot_mem : (1 : DirichletCharacter ℂ q) ∉ nonprincipalChars q := by
    simp [mem_nonprincipalChars]
  rw [hsplit_univ, sum_insert hnot_mem, unitCharSum_principal_prime hq c] at hparseval
  have hinv_sum :
      (∑ χ ∈ nonprincipalChars q, ‖unitCharSum (addSum c 0 N q) χ‖ ^ 2) =
        ∑ χ ∈ nonprincipalChars q, ‖unitCharSum (addSum c 0 N q) χ⁻¹‖ ^ 2 := by
    refine Finset.sum_bij (fun χ _ => χ⁻¹) ?_ ?_ ?_ ?_
    · intro χ hχ
      exact mem_nonprincipalChars.mpr (inv_ne_one.mpr (mem_nonprincipalChars.mp hχ))
    · intro χ _ ψ _ h
      simpa only [inv_inv] using congrArg Inv.inv h
    · intro ψ hψ
      exact ⟨ψ⁻¹, mem_nonprincipalChars.mpr (inv_ne_one.mpr (mem_nonprincipalChars.mp hψ)), inv_inv ψ⟩
    · intro χ _
      rw [inv_inv]
  have hgauss_sum :
      (∑ χ ∈ nonprincipalChars q, ‖unitCharSum (addSum c 0 N q) χ⁻¹‖ ^ 2) =
        (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl (fun χ hχ => ?_)
    exact (n_mul_norm_charSum_sq (prime_isPrimitive_of_ne_one hq (mem_nonprincipalChars.mp hχ)) c 0 N).symm
  linarith [hparseval, hinv_sum, hgauss_sum]

/-- Cauchy-Schwarz + Gauss-Parseval bound for any subset `E` of nonprincipal characters
in the phase-preserving linear character expansion. -/
theorem linearCharPiece_norm_sq_le {N q a : ℕ} (hq : q.Prime) (c : ℕ → ℂ)
    (E : Finset (DirichletCharacter ℂ q)) (hE : E ⊆ nonprincipalChars q) :
    ‖linearCharPiece N q a c E‖ ^ 2 ≤
      ((E.card : ℝ) / (q.totient : ℝ)) * denominatorEnergy N q c := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hcs :
      ‖∑ χ ∈ E, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2 ≤
        (E.card : ℝ) * ∑ χ ∈ E,
          ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2 := by
    calc ‖∑ χ ∈ E, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2
        ≤ (∑ χ ∈ E, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (E.card : ℝ) * ∑ χ ∈ E,
            ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
  have hterm :
      (∑ χ ∈ E, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2) ≤
        (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
    calc _ ≤ ∑ χ ∈ E, (q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2 := by
          refine sum_le_sum (fun χ hχ => ?_)
          have hprim : χ.IsPrimitive := prime_isPrimitive_of_ne_one hq (mem_nonprincipalChars.mp (hE hχ))
          have hprim_inv : χ⁻¹.IsPrimitive := by
            rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
            exact hprim
          have hgn : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := norm_gaussSum_sq hprim_inv
          have hchi : ‖χ (a : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          rw [norm_mul, norm_mul, mul_pow, mul_pow, hgn]
          have hsq1 : ‖χ (a : ZMod q)‖ ^ 2 ≤ 1 := by
            have := norm_nonneg (χ (a : ZMod q))
            nlinarith
          have hnn : 0 ≤ (q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2 := by positivity
          calc ‖χ (a : ZMod q)‖ ^ 2 * (q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2
              = ‖χ (a : ZMod q)‖ ^ 2 * ((q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2) := by ring
            _ ≤ 1 * ((q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2) := mul_le_mul_of_nonneg_right hsq1 hnn
            _ = (q : ℝ) * ‖charSum c 0 N q χ‖ ^ 2 := one_mul _
      _ = (q : ℝ) * ∑ χ ∈ E, ‖charSum c 0 N q χ‖ ^ 2 := (mul_sum ..).symm
      _ ≤ (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg q)
  have hparseval :
      (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 ≤
        (q.totient : ℝ) * denominatorEnergy N q c := by
    have hp := denominatorEnergy_eq_principal_add_nonprincipal_chars (N := N) hq c
    linarith [sq_nonneg ‖(q.totient : ℂ) * divisiblePart N q c - charSum c 0 N q 1‖]
  rw [linearCharPiece_eq]
  rw [norm_div, Complex.norm_natCast, div_pow]
  calc ‖∑ χ ∈ E, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum c 0 N q χ‖ ^ 2 /
        (q.totient : ℝ) ^ 2
      ≤ ((E.card : ℝ) * ((q.totient : ℝ) * denominatorEnergy N q c)) / (q.totient : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact hcs.trans (mul_le_mul_of_nonneg_left (hterm.trans hparseval) (Nat.cast_nonneg _))
    _ = ((E.card : ℝ) / (q.totient : ℝ)) * denominatorEnergy N q c := by
        field_simp [hphi_pos.ne']

private lemma band_total_prime_energy (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, denominatorEnergy N q primeWeight) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt primeWeight
  have hphase (k : ℕ) (x : ℝ) : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
  have hfull : (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q primeWeight) ≤
      (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖primeWeight m‖ ^ 2 := by
    simpa only [denominatorEnergy, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range,
      hphase] using hsieve
  have hw : (∑ m ∈ range N, ‖primeWeight m‖ ^ 2) ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ) := by
    calc (∑ m ∈ range N, ‖primeWeight m‖ ^ 2)
        ≤ ∑ m ∈ range N, ArithmeticFunction.vonMangoldt m * Real.log (N : ℝ) := by
          refine sum_le_sum (fun m hm => ?_)
          by_cases hp : m.Prime
          · simp only [primeWeight, hp, ↓reduceIte, mangoldt, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, sq]
            have hmN : m < N := mem_range.mp hm
            have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hmN.le))
            exact mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
          · simp only [primeWeight, hp, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog
      _ = (∑ m ∈ range N, ArithmeticFunction.vonMangoldt m) * Real.log (N : ℝ) := (sum_mul ..).symm
      _ ≤ ((Real.log 4 + 4) * (N : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (Chebyshev.sum_range_vonMangoldt_le N) hlog
      _ = (Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ) := by ring
  have hsub : band N ⊆ Icc 1 N.sqrt := fun q hq => by
    obtain ⟨h2, hQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨by omega, hQ⟩
  have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  calc (∑ q ∈ band N, denominatorEnergy N q primeWeight)
      ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q primeWeight :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖primeWeight m‖ ^ 2 := hfull
    _ ≤ ((Real.pi + 1) * (N : ℝ)) * ((Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul (by linarith) hw (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by ring

/-- Sparse character elimination in the phase-preserving linear expansion:
any selection of at most `N^(5/12)` nonprincipal characters per modulus `q in band N`
contributes at most `4 (pi + 1) (log 4 + 4) N^(23/12) log N` in squared `L^2(band N)` norm. -/
theorem linear_sparse_char_elimination (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hE_sub : ∀ q ∈ band N, E q ⊆ nonprincipalChars q)
    (hE_card : ∀ q ∈ band N, ((E q).card : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ)) :
    (∑ q ∈ band N, ‖linearCharPiece N q (a q) primeWeight (E q)‖ ^ 2) ≤
      4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ q ∈ band N,
      ‖linearCharPiece N q (a q) primeWeight (E q)‖ ^ 2 ≤
        4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight := by
    intro q hq
    obtain ⟨_, hqPrime, hq4⟩ := mem_filter.mp hq
    have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqPrime.pos
    have hphi_ge : Real.sqrt (N : ℝ) ≤ 4 * (q.totient : ℝ) := by
      have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hqPrime, Nat.cast_sub hqPrime.one_le, Nat.cast_one]
      have h4R : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hq4
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqPrime.two_le
      have hsqrt : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    have hrat : ((E q).card : ℝ) / (q.totient : ℝ) ≤ 4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) := by
      rw [div_le_iff₀ hphi_pos]
      have h1 : (N : ℝ) ^ (5 / 12 : ℝ) = (N : ℝ) ^ (-(1 / 12 : ℝ)) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; congr 1; norm_num
      calc ((E q).card : ℝ)
          ≤ (N : ℝ) ^ (5 / 12 : ℝ) := hE_card q hq
        _ = (N : ℝ) ^ (-(1 / 12 : ℝ)) * Real.sqrt (N : ℝ) := h1
        _ ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) * (4 * (q.totient : ℝ)) :=
            mul_le_mul_of_nonneg_left hphi_ge (Real.rpow_nonneg hNpos.le _)
        _ = 4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) * (q.totient : ℝ) := by ring
    exact (linearCharPiece_norm_sq_le hqPrime primeWeight (E q) (hE_sub q hq)).trans
      (mul_le_mul_of_nonneg_right hrat (sum_nonneg fun _ _ => sq_nonneg _))
  have hexp : (N : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ (23 / 12 : ℝ) := by
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hNpos]; congr 1; norm_num
  calc (∑ q ∈ band N, ‖linearCharPiece N q (a q) primeWeight (E q)‖ ^ 2)
      ≤ ∑ q ∈ band N, 4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight :=
        sum_le_sum hterm
    _ = 4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) * ∑ q ∈ band N, denominatorEnergy N q primeWeight :=
        (mul_sum ..).symm
    _ ≤ 4 * (N : ℝ) ^ (-(1 / 12 : ℝ)) *
          ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (band_total_prime_energy N hN) (by positivity)
    _ = 4 * (Real.pi + 1) * (Real.log 4 + 4) *
          ((N : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ 2) * Real.log (N : ℝ) := by ring
    _ = 4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log (N : ℝ) := by
        rw [hexp]

/-- Unconditional character-count bound on low-energy prime moduli:
every `q in lowEnergyPrimeBand N` has at most `N^(5/12)` nonprincipal characters with
`|T_p(N, q, chi)| > N^(19/30)`. -/
theorem largePrimeChars_card_le {N q : ℕ} (hN : 1 ≤ N) (hq : q ∈ lowEnergyPrimeBand N) :
    ((largePrimeChars N q).card : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hqBand, hqE⟩ := mem_filter.mp hq
  have hqPrime : q.Prime := (mem_filter.mp hqBand).2.1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqPrime.pos
  have hchar_tot : (∑ χ ∈ nonprincipalChars q, ‖charSum primeWeight 0 N q χ‖ ^ 2) ≤
      denominatorEnergy N q primeWeight := by
    have hp := denominatorEnergy_eq_principal_add_nonprincipal_chars (N := N) hqPrime primeWeight
    have hphi_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hnn : 0 ≤ denominatorEnergy N q primeWeight := sum_nonneg fun _ _ => sq_nonneg _
    have hmul : (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum primeWeight 0 N q χ‖ ^ 2 ≤
        (q : ℝ) * denominatorEnergy N q primeWeight := by
      have h1 : (q.totient : ℝ) * denominatorEnergy N q primeWeight ≤
          (q : ℝ) * denominatorEnergy N q primeWeight :=
        mul_le_mul_of_nonneg_right hphi_le hnn
      linarith [sq_nonneg ‖(q.totient : ℂ) * divisiblePart N q primeWeight -
        charSum primeWeight 0 N q 1‖]
    exact le_of_mul_le_mul_left hmul hq_pos
  have hlow : ((largePrimeChars N q).card : ℝ) * (N : ℝ) ^ (38 / 30 : ℝ) ≤
      ∑ χ ∈ nonprincipalChars q, ‖charSum primeWeight 0 N q χ‖ ^ 2 := by
    have hsq : ((N : ℝ) ^ (19 / 30 : ℝ)) ^ 2 = (N : ℝ) ^ (38 / 30 : ℝ) := by
      rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; norm_num
    calc ((largePrimeChars N q).card : ℝ) * (N : ℝ) ^ (38 / 30 : ℝ)
        = ∑ _χ ∈ largePrimeChars N q, ((N : ℝ) ^ (19 / 30 : ℝ)) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hsq]
      _ ≤ ∑ χ ∈ largePrimeChars N q, ‖charSum primeWeight 0 N q χ‖ ^ 2 :=
          sum_le_sum (fun χ hχ => pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _)
            (mem_filter.mp hχ).2.le 2)
      _ ≤ ∑ χ ∈ nonprincipalChars q, ‖charSum primeWeight 0 N q χ‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcomb : (N : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (38 / 30 : ℝ) = (N : ℝ) ^ (101 / 60 : ℝ) := by
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hNpos (38 / 30 : ℝ))
  calc ((largePrimeChars N q).card : ℝ) * (N : ℝ) ^ (38 / 30 : ℝ)
      ≤ denominatorEnergy N q primeWeight := hlow.trans hchar_tot
    _ ≤ (N : ℝ) ^ (101 / 60 : ℝ) := hqE.le
    _ = (N : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (38 / 30 : ℝ) := hcomb.symm

private lemma prime_divisible_and_principal_energy (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, ‖divisiblePart N q primeWeight‖ ^ 2) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ∧
    (∑ q ∈ band N, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) ≤
      16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hcard_band : ((band N).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (band N).card ≤ N.sqrt := by
      unfold band
      have h := card_filter_le (s := Icc 2 N.sqrt) (p := fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
      rw [Nat.card_Icc] at h; omega
    exact (show ((band N).card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast h1).trans
      Real.nat_sqrt_le_real_sqrt
  constructor
  · calc (∑ q ∈ band N, ‖divisiblePart N q primeWeight‖ ^ 2)
        ≤ ∑ _q ∈ band N, (Real.log (N : ℝ)) ^ 2 := by
          refine sum_le_sum (fun q hq => ?_)
          have hqPrime : q.Prime := (mem_filter.mp hq).2.1
          have hsub : ((range N).filter (fun m => q ∣ m)).filter Nat.Prime ⊆ {q} := by
            intro m hm
            obtain ⟨hm1, hmP⟩ := mem_filter.mp hm
            have hdvd : q ∣ m := (mem_filter.mp hm1).2
            rcases (Nat.dvd_prime hmP).mp hdvd with h1 | h2
            · exact (hqPrime.ne_one h1).elim
            · exact mem_singleton.mpr h2.symm
          have hdiv_eq : divisiblePart N q primeWeight =
              ∑ m ∈ ((range N).filter (fun m => q ∣ m)).filter Nat.Prime, mangoldt m := by
            unfold divisiblePart
            conv_rhs => rw [sum_filter]
            refine sum_congr rfl (fun m _ => ?_)
            by_cases hp : m.Prime <;> simp [primeWeight, hp]
          have hnorm_le : ‖divisiblePart N q primeWeight‖ ≤ Real.log (N : ℝ) := by
            rw [hdiv_eq]
            by_cases hqN : q < N
            · calc ‖∑ m ∈ ((range N).filter (fun m => q ∣ m)).filter Nat.Prime, mangoldt m‖
                  ≤ ∑ m ∈ ((range N).filter (fun m => q ∣ m)).filter Nat.Prime, ‖mangoldt m‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ m ∈ ({q} : Finset ℕ), ‖mangoldt m‖ :=
                    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
                _ = ‖mangoldt q‖ := sum_singleton _ _
                _ ≤ Real.log (N : ℝ) := by
                    rw [mangoldt, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (by exact_mod_cast hqPrime.pos) (by exact_mod_cast hqN.le))
            · have hempty : ((range N).filter (fun m => q ∣ m)).filter Nat.Prime = ∅ := by
                ext m
                simp only [mem_filter, mem_range, notMem_empty, iff_false]
                rintro ⟨⟨hmN, hdvd⟩, hmP⟩
                rcases (Nat.dvd_prime hmP).mp hdvd with h1 | h2
                · exact hqPrime.ne_one h1
                · omega
              rw [hempty, sum_empty, norm_zero]
              exact hlog
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ((band N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by simp
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_band (sq_nonneg _)
  · have hchar1_le : ∀ q : ℕ, ‖charSum primeWeight 0 N q 1‖ ≤ (Real.log 4 + 4) * (N : ℝ) := by
      intro q
      unfold charSum
      rw [Nat.zero_add, Nat.Ico_zero_eq_range]
      calc ‖∑ k ∈ range N, primeWeight k * (1 : DirichletCharacter ℂ q) (k : ZMod q)‖
          ≤ ∑ k ∈ range N, ‖primeWeight k * (1 : DirichletCharacter ℂ q) (k : ZMod q)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ range N, ArithmeticFunction.vonMangoldt k := by
            refine sum_le_sum (fun k _ => ?_)
            rw [norm_mul]
            refine (mul_le_of_le_one_right (norm_nonneg _)
              ((1 : DirichletCharacter ℂ q).norm_le_one _)).trans ?_
            by_cases hp : k.Prime
            · simp only [primeWeight, hp, ↓reduceIte, mangoldt, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_rfl]
            · simp only [primeWeight, hp, ↓reduceIte, norm_zero]
              exact ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.sum_range_vonMangoldt_le N
    have hN32 : Real.sqrt (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    calc (∑ q ∈ band N, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2)
        ≤ ∑ _q ∈ band N, (4 * (Real.log 4 + 4) * Real.sqrt (N : ℝ)) ^ 2 := by
          refine sum_le_sum (fun q hq => ?_)
          obtain ⟨_, hqPrime, hq4⟩ := mem_filter.mp hq
          have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqPrime.pos
          have hphi_ge : Real.sqrt (N : ℝ) ≤ 4 * (q.totient : ℝ) := by
            have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
              rw [Nat.totient_prime hqPrime, Nat.cast_sub hqPrime.one_le, Nat.cast_one]
            have h4R : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hq4
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqPrime.two_le
            have hsqrt : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
              Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
            linarith
          have hnorm_le : ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ≤
              4 * (Real.log 4 + 4) * Real.sqrt (N : ℝ) := by
            rw [norm_div, Complex.norm_natCast, div_le_iff₀ hphi_pos]
            calc ‖charSum primeWeight 0 N q 1‖
                ≤ (Real.log 4 + 4) * (N : ℝ) := hchar1_le q
              _ = (Real.log 4 + 4) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
                  rw [Real.mul_self_sqrt hNpos.le]
              _ ≤ (Real.log 4 + 4) * (Real.sqrt (N : ℝ) * (4 * (q.totient : ℝ))) := by
                  gcongr
              _ = 4 * (Real.log 4 + 4) * Real.sqrt (N : ℝ) * (q.totient : ℝ) := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ((band N).card : ℝ) * (16 * (Real.log 4 + 4) ^ 2 * (N : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
          ring
      _ ≤ Real.sqrt (N : ℝ) * (16 * (Real.log 4 + 4) ^ 2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_band (by positivity)
      _ = 16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← hN32]; ring

private lemma highEnergyPrimeBand_energy_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ highEnergyPrimeBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  obtain ⟨K₁, hK₁⟩ := Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b (δ / 4) (by positivity)
  let C : ℝ := 4 * (Real.pi + 1) * (Real.log 4 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hev_log : ∀ᶠ N : ℕ in atTop,
      C * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) ∧
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / C by positivity)
    have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 10 + δ / 4 by positivity)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
      tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop (2 : ℕ)] with N hn1 hn2 hN2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hn1 hn2
    constructor
    · calc C * Real.log (N : ℝ)
          ≤ C * (1 / C * (N : ℝ) ^ (δ / 2)) := mul_le_mul_of_nonneg_left hn1 hC.le
        _ = (N : ℝ) ^ (δ / 2) := by field_simp [hC.ne']
    · have hexp : Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 10 + δ / 4 : ℝ) =
          (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; congr 1; ring
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 2 * Real.sqrt (N : ℝ) * (1 / 2 * (N : ℝ) ^ (3 / 10 + δ / 4 : ℝ)) := by gcongr
        _ = Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 10 + δ / 4 : ℝ) := by ring
        _ = (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := hexp
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hev_log
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN hN2 a ha
  have hN1 : K₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2' : K₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  obtain ⟨hlogC, hhp_small⟩ := hK₂ N hN2'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcard : ((highEnergyPrimeBand N).card : ℝ) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ) := by
    have hlow : ((highEnergyPrimeBand N).card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) ≤
        ∑ q ∈ band N, denominatorEnergy N q primeWeight := by
      calc ((highEnergyPrimeBand N).card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
          = ∑ _q ∈ highEnergyPrimeBand N, (N : ℝ) ^ (101 / 60 : ℝ) := by simp
        _ ≤ ∑ q ∈ highEnergyPrimeBand N, denominatorEnergy N q primeWeight :=
            sum_le_sum (fun q hq => (mem_filter.mp hq).2)
        _ ≤ ∑ q ∈ band N, denominatorEnergy N q primeWeight :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    have hcomb : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNpos, show (19 / 60 : ℝ) + 101 / 60 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hNpos (101 / 60 : ℝ))
    calc ((highEnergyPrimeBand N).card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
        ≤ (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log (N : ℝ) :=
          hlow.trans (band_total_prime_energy N hN2)
      _ = ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)) *
            (N : ℝ) ^ (101 / 60 : ℝ) := by rw [← hcomb]; ring
  have hhp_pt : ∀ x : ℝ, ‖expSum N higherPowerWeight x‖ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    intro x
    unfold expSum
    calc ‖∑ m ∈ range N, higherPowerWeight m *
            Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ m ∈ range N, ‖higherPowerWeight m *
            Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = ∑ m ∈ range N, if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
          refine sum_congr rfl (fun m _ => ?_)
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          by_cases hp : m.Prime
          · simp [higherPowerWeight, hp]
          · simp [higherPowerWeight, hp, mangoldt, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ m ∈ Icc 0 N, if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hm).le⟩
          · intro m _ _; split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
      _ = Chebyshev.psi N - Chebyshev.theta N := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
            ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), sum_filter]
          simp
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
          Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N by omega))
  have hpt : ∀ q ∈ highEnergyPrimeBand N,
      ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2 ≤
        4 * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) := by
    intro q hq
    obtain ⟨hIcc, hqPrime, hq4⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hq_sq : q ^ 2 ≤ N := by simpa [sq] using Nat.le_sqrt.mp (mem_Icc.mp hIcc).2
    obtain ⟨hlt, hcop⟩ := ha q hqPrime
    have hM := hK₁ N q (a q) hN1 hN2 hqPrime hq_sq hq4 hlt hcop ((a q : ℝ) / (q : ℝ))
      (by rw [sub_self, abs_zero]; positivity)
    have hdiff : expSum N primeWeight ((a q : ℝ) / (q : ℝ)) =
        expSum N mangoldt ((a q : ℝ) / (q : ℝ)) - expSum N higherPowerWeight ((a q : ℝ) / (q : ℝ)) := by
      unfold expSum
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun m _ => ?_)
      by_cases hp : m.Prime <;> simp [primeWeight, higherPowerWeight, hp]
    have hnorm : ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ≤ 2 * (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := by
      rw [hdiff]
      calc _ ≤ ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ +
              ‖expSum N higherPowerWeight ((a q : ℝ) / (q : ℝ))‖ := norm_sub_le _ _
        _ ≤ (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
            exact add_le_add hM (hhp_pt _)
        _ ≤ 2 * (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := by linarith
    have hsq : (2 * (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 = 4 * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hNpos.le]
      congr 1
      · norm_num
      · congr 1; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq hsq
  have hexp : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) * (N : ℝ) ^ (δ / 2) =
      (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
  calc (∑ q ∈ highEnergyPrimeBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2)
      ≤ ∑ _q ∈ highEnergyPrimeBand N, 4 * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) := sum_le_sum hpt
    _ = ((highEnergyPrimeBand N).card : ℝ) * (4 * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ)) := by simp
    _ ≤ ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)) *
          (4 * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ)) * (C * Real.log (N : ℝ)) := by
        dsimp only [C]; ring
    _ ≤ ((N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ)) * (N : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_left hlogC (by positivity)
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp

/-- Headline Target B Theorem (Phase-Preserving Linear Character Reduction with Unconditional
`N^(19/30)` Large-Character Elimination):
the frozen target `L-goldbach-worst-numerator-quadratic-mean` is losslessly equivalent to
bounding the phase-preserving linear Gauss-sum character piece summed over
`q in lowBand N ∩ lowEnergyPrimeBand N` and restricted strictly to nonprincipal characters
with `|T_p(N, q, chi)| <= N^(19/30)`. -/
theorem phase_preserving_character_reduction_iff :
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a → energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ GoldbachVaughanProgress.lowBand N ∩ lowEnergyPrimeBand N,
          ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  classical
  have hpiece_split (N q a : ℕ) :
      linearCharPiece N q a primeWeight (nonprincipalChars q) =
        linearCharPiece N q a primeWeight (smallPrimeChars N q) +
        linearCharPiece N q a primeWeight (largePrimeChars N q) := by
    by_cases hq0 : q = 0
    · simp [linearCharPiece, hq0]
    have : NeZero q := ⟨hq0⟩
    rw [linearCharPiece_eq, linearCharPiece_eq, linearCharPiece_eq, ← add_div]
    congr 1
    have hu : nonprincipalChars q = smallPrimeChars N q ∪ largePrimeChars N q := by
      ext χ
      simp only [smallPrimeChars, largePrimeChars, mem_union, mem_filter]
      constructor
      · intro hχ
        by_cases hle : ‖charSum primeWeight 0 N q χ‖ ≤ (N : ℝ) ^ (19 / 30 : ℝ)
        · exact Or.inl ⟨hχ, hle⟩
        · exact Or.inr ⟨hχ, not_le.mp hle⟩
      · rintro (⟨hχ, _⟩ | ⟨hχ, _⟩) <;> exact hχ
    have hd : Disjoint (smallPrimeChars N q) (largePrimeChars N q) := by
      rw [Finset.disjoint_left]
      intro χ h1 h2
      have hle := (mem_filter.mp h1).2
      have hgt := (mem_filter.mp h2).2
      linarith
    conv_lhs => rw [hu]
    exact sum_union hd
  have hsq4 : ∀ w x y z : ℂ,
      ‖w + x + y + z‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 + 4 * ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
    intro w x y z
    have htri : ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := by
      calc ‖w + x + y + z‖ ≤ ‖w + x + y‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (‖w + x‖ + ‖y‖) + ‖z‖ := by linarith [norm_add_le (w + x) y]
        _ ≤ (‖w‖ + ‖x‖) + ‖y‖ + ‖z‖ := by linarith [norm_add_le w x]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖w‖ - ‖x‖), sq_nonneg (‖w‖ - ‖y‖), sq_nonneg (‖w‖ - ‖z‖),
      sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]
  have haux_budget (δ : ℝ) (hδ : 0 < δ) :
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ,
        (∑ q ∈ band N, ‖divisiblePart N q primeWeight‖ ^ 2) +
        (∑ q ∈ band N, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) +
        (∑ q ∈ lowEnergyPrimeBand N,
          ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    let C : ℝ := 4 * (Real.pi + 1) * (Real.log 4 + 4) + 16 * (Real.log 4 + 4) ^ 2 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hev : ∀ᶠ N : ℕ in atTop,
        C * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ δ ∧ (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ).bound
        (show (0 : ℝ) < 1 / C by positivity)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
        eventually_ge_atTop (3 : ℕ)] with N hn hL hN3
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
        abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hn
      refine ⟨?_, hL⟩
      calc C * (Real.log (N : ℝ)) ^ 2
          ≤ C * (1 / C * (N : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hn hC.le
        _ = (N : ℝ) ^ δ := by field_simp [hC.ne']
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    refine ⟨max K 3, ?_⟩
    intro N hN hN2 a
    obtain ⟨hClog, hL1⟩ := hK N ((le_max_left _ _).trans hN)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    obtain ⟨hdiv, hprin⟩ := prime_divisible_and_principal_energy N hN2
    let E : (q : ℕ) → Finset (DirichletCharacter ℂ q) :=
      fun q => if q ∈ lowEnergyPrimeBand N then largePrimeChars N q else ∅
    have hlarge :
        (∑ q ∈ lowEnergyPrimeBand N,
          ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) ≤
          4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log (N : ℝ) := by
      have h1 :
          (∑ q ∈ lowEnergyPrimeBand N,
            ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) ≤
            ∑ q ∈ band N, ‖linearCharPiece N q (a q) primeWeight (E q)‖ ^ 2 := by
        have hsub : lowEnergyPrimeBand N ⊆ band N := filter_subset _ _
        calc _ = ∑ q ∈ lowEnergyPrimeBand N, ‖linearCharPiece N q (a q) primeWeight (E q)‖ ^ 2 :=
              sum_congr rfl (fun q hq => by simp [E, hq])
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      refine h1.trans (linear_sparse_char_elimination N hN2 a E ?_ ?_)
      · intro q _
        dsimp only [E]
        split_ifs
        · exact filter_subset _ _
        · exact empty_subset _
      · intro q _
        dsimp only [E]
        split_ifs with hqL
        · exact largePrimeChars_card_le (by omega) hqL
        · simp [Real.rpow_nonneg hNpos.le]
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (23 / 12 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h32_le : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (23 / 12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hL_le_sq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h1_le_sq : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hadd : (N : ℝ) ^ (23 / 12 : ℝ) * (N : ℝ) ^ δ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [← Real.rpow_add hNpos]
    calc _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) +
            4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log (N : ℝ) := by
          linarith [hdiv, hprin, hlarge]
      _ ≤ (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have h1 : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
              (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
          have h2 : 16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) ≤
              16 * (Real.log 4 + 4) ^ 2 * (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
            have := mul_le_mul h32_le h1_le_sq (by norm_num) (Real.rpow_nonneg hNpos.le _)
            nlinarith [sq_nonneg (Real.log 4 + 4)]
          have h3 : 4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log (N : ℝ) ≤
              4 * (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_sq (by positivity)
          linarith
      _ = (N : ℝ) ^ (23 / 12 : ℝ) * (C * (Real.log (N : ℝ)) ^ 2) := by dsimp only [C]; ring
      _ ≤ (N : ℝ) ^ (23 / 12 : ℝ) * (N : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left hClog (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hadd
  constructor
  · intro htarget δ hδ
    obtain ⟨K₁, hK₁⟩ := htarget (δ / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := haux_budget (δ / 2) (by positivity)
    obtain ⟨K₃, hK₃⟩ := higherPower_eventually
    obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (20 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ K₄), ?_⟩
    intro N hN hN2 a ha
    have hN1 : K₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
    have hN2' : K₂ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
    have hN3 : K₃ ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
    have hN4 : K₄ ≤ N := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    let Q := GoldbachVaughanProgress.lowBand N ∩ lowEnergyPrimeBand N
    have hQ_sub_low : Q ⊆ lowEnergyPrimeBand N := inter_subset_right
    have hQ_sub_band : Q ⊆ band N := hQ_sub_low.trans (filter_subset _ _)
    have hpt : ∀ q ∈ Q,
        ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2 ≤
          4 * ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2 +
          4 * ‖divisiblePart N q primeWeight‖ ^ 2 +
          4 * ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2 +
          4 * ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2 := by
      intro q hq
      have hqPrime : q.Prime := (mem_filter.mp (hQ_sub_band hq)).2.1
      obtain ⟨hlt, hcop⟩ := ha q hqPrime
      have hdec := expSum_eq_gauss_char_decomp (N := N) hqPrime hlt hcop primeWeight
      rw [hpiece_split N q (a q)] at hdec
      have hsol : linearCharPiece N q (a q) primeWeight (smallPrimeChars N q) =
          expSum N primeWeight ((a q : ℝ) / (q : ℝ)) +
          (-divisiblePart N q primeWeight) +
          (charSum primeWeight 0 N q 1 / (q.totient : ℂ)) +
          (-linearCharPiece N q (a q) primeWeight (largePrimeChars N q)) := by
        linear_combination -hdec
      rw [hsol]
      refine (hsq4 _ _ _ _).trans_eq ?_
      simp only [norm_neg]
    have hprime_E : energy N a primeWeight ≤ 2 * energy N a mangoldt + 2 * energy N a higherPowerWeight := by
      have hsp (x : ℝ) : expSum N primeWeight x = expSum N mangoldt x - expSum N higherPowerWeight x := by
        unfold expSum; rw [← sum_sub_distrib]
        refine sum_congr rfl (fun m _ => by by_cases hp : m.Prime <;> simp [primeWeight, higherPowerWeight, hp])
      unfold energy
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum (fun q _ => ?_)
      rw [hsp]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖expSum N mangoldt ((a q : ℝ) / q)‖ -
          ‖expSum N higherPowerWeight ((a q : ℝ) / q)‖)])
    have hpow_le : energy N a higherPowerWeight ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (hK₃ N hN3 hN2 a ha).trans (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith))
    have hprime_bound : energy N a primeWeight ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by
      linarith [hprime_E, hK₁ N hN1 hN2 a ha, hpow_le]
    have hsum_le :
        (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2) ≤
          4 * energy N a primeWeight +
          4 * ((∑ q ∈ band N, ‖divisiblePart N q primeWeight‖ ^ 2) +
               (∑ q ∈ band N, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) +
               (∑ q ∈ lowEnergyPrimeBand N,
                 ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2)) := by
      calc (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2)
          ≤ ∑ q ∈ Q, (4 * ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2 +
              4 * ‖divisiblePart N q primeWeight‖ ^ 2 +
              4 * ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2 +
              4 * ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) := sum_le_sum hpt
        _ = 4 * (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
            4 * (∑ q ∈ Q, ‖divisiblePart N q primeWeight‖ ^ 2) +
            4 * (∑ q ∈ Q, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) +
            4 * (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) := by
            simp only [sum_add_distrib, ← mul_sum]
        _ ≤ _ := by
            have s1 := sum_le_sum_of_subset_of_nonneg hQ_sub_band (f := fun q => ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) (fun _ _ _ => sq_nonneg _)
            have s2 := sum_le_sum_of_subset_of_nonneg hQ_sub_band (f := fun q => ‖divisiblePart N q primeWeight‖ ^ 2) (fun _ _ _ => sq_nonneg _)
            have s3 := sum_le_sum_of_subset_of_nonneg hQ_sub_band (f := fun q => ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) (fun _ _ _ => sq_nonneg _)
            have s4 := sum_le_sum_of_subset_of_nonneg hQ_sub_low (f := fun q => ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) (fun _ _ _ => sq_nonneg _)
            unfold energy
            linarith
    have haux := hK₂ N hN2' hN2 a
    have h20_ge : (20 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₄ N hN4
    have h20 : (20 : ℝ) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      have hm := mul_le_mul_of_nonneg_right h20_ge (Real.rpow_nonneg hNpos.le ((23 : ℝ) / 12 + δ / 2))
      have hadd : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) =
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      linarith
    exact hsum_le.trans (by linarith)
  · intro hsmall
    apply primes_suffice
    intro δ hδ
    obtain ⟨K₁, hK₁⟩ := hsmall (δ / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := haux_budget (δ / 2) (by positivity)
    obtain ⟨K₃, hK₃⟩ := highEnergyPrimeBand_energy_eventually (δ / 2) (by positivity)
    obtain ⟨K₄, hK₄⟩ := Conjectures.Cuts.Task62d5ff312e34770dc228a989 (δ / 2) (by positivity)
    obtain ⟨K₅, hK₅⟩ := higherPower_eventually
    obtain ⟨K₆, hK₆⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (16 : ℝ)))
    refine ⟨max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ K₆), ?_⟩
    intro N hN hN2 a ha
    have hN1 : K₁ ≤ N := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)).trans hN
    have hN2' : K₂ ≤ N := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hN
    have hN3 : K₃ ≤ N := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hN
    have hN4 : K₄ ≤ N := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hN
    have hN5 : K₅ ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
    have hN6 : K₆ ≤ N := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    let Q := GoldbachVaughanProgress.lowBand N ∩ lowEnergyPrimeBand N
    have hcover : band N ⊆ GoldbachVaughanProgress.hiBand N ∪ highEnergyPrimeBand N ∪ Q := by
      intro q hq
      by_cases hhi : (N : ℝ) ^ (11 / 60 : ℝ) ≤ GoldbachVaughanProgress.largeNumCount N q
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, hhi⟩))
      · by_cases hE : (N : ℝ) ^ (101 / 60 : ℝ) ≤ denominatorEnergy N q primeWeight
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, hE⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hq, not_le.mp hhi⟩,
            mem_filter.mpr ⟨hq, not_le.mp hE⟩⟩)
    have hE_split :
        energy N a primeWeight ≤
          (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
          (∑ q ∈ highEnergyPrimeBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
          (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) := by
      unfold energy
      have h1 := sum_le_sum_of_subset_of_nonneg hcover (f := fun q => ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) (fun _ _ _ => sq_nonneg _)
      have hu1 : ∀ s t : Finset ℕ,
          (∑ q ∈ s ∪ t, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
            (∑ q ∈ s, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
            (∑ q ∈ t, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) := by
        intro s t
        have := sum_union_inter (s₁ := s) (s₂ := t)
          (f := fun q => ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2)
        have hi : 0 ≤ ∑ q ∈ s ∩ t, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        linarith
      linarith [h1, hu1 (GoldbachVaughanProgress.hiBand N ∪ highEnergyPrimeBand N) Q,
        hu1 (GoldbachVaughanProgress.hiBand N) (highEnergyPrimeBand N)]
    have hhi_prime :
        (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          3 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by
      have hsp (x : ℝ) : expSum N primeWeight x = expSum N mangoldt x - expSum N higherPowerWeight x := by
        unfold expSum; rw [← sum_sub_distrib]
        refine sum_congr rfl (fun m _ => by by_cases hp : m.Prime <;> simp [primeWeight, higherPowerWeight, hp])
      have hhi_sub : GoldbachVaughanProgress.hiBand N ⊆ band N := filter_subset _ _
      have h1 : (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          2 * (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) +
          2 * energy N a higherPowerWeight := by
        have hstep : (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
            ∑ q ∈ GoldbachVaughanProgress.hiBand N,
              (2 * ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2 +
               2 * ‖expSum N higherPowerWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) := by
          refine sum_le_sum (fun q _ => ?_)
          rw [hsp]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
            (by nlinarith [sq_nonneg (‖expSum N mangoldt ((a q : ℝ) / q)‖ -
              ‖expSum N higherPowerWeight ((a q : ℝ) / q)‖)])
        rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hstep
        have hs := sum_le_sum_of_subset_of_nonneg hhi_sub
          (f := fun q => ‖expSum N higherPowerWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) (fun _ _ _ => sq_nonneg _)
        unfold energy
        linarith
      have hM : (∑ q ∈ GoldbachVaughanProgress.hiBand N, ‖expSum N mangoldt ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) / 2 := hK₄ N hN4 hN2 a ha
      have hP : energy N a higherPowerWeight ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
        (hK₅ N hN5 hN2 a ha).trans (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith))
      linarith
    have hQ_bound :
        (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
          8 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by
      have hQ_sub_low : Q ⊆ lowEnergyPrimeBand N := inter_subset_right
      have hQ_sub_band : Q ⊆ band N := hQ_sub_low.trans (filter_subset _ _)
      have hpt : ∀ q ∈ Q,
          ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2 ≤
            4 * ‖divisiblePart N q primeWeight‖ ^ 2 +
            4 * ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2 +
            4 * ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2 +
            4 * ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2 := by
        intro q hq
        have hqPrime : q.Prime := (mem_filter.mp (hQ_sub_band hq)).2.1
        obtain ⟨hlt, hcop⟩ := ha q hqPrime
        have hdec := expSum_eq_gauss_char_decomp (N := N) hqPrime hlt hcop primeWeight
        rw [hpiece_split N q (a q)] at hdec
        have hrew : expSum N primeWeight ((a q : ℝ) / (q : ℝ)) =
            divisiblePart N q primeWeight +
            (-(charSum primeWeight 0 N q 1 / (q.totient : ℂ))) +
            linearCharPiece N q (a q) primeWeight (smallPrimeChars N q) +
            linearCharPiece N q (a q) primeWeight (largePrimeChars N q) := by
          linear_combination hdec
        rw [hrew]
        refine (hsq4 _ _ _ _).trans_eq ?_
        simp only [norm_neg]
      have hsum :
          (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / (q : ℝ))‖ ^ 2) ≤
            4 * ((∑ q ∈ band N, ‖divisiblePart N q primeWeight‖ ^ 2) +
                 (∑ q ∈ band N, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) +
                 (∑ q ∈ lowEnergyPrimeBand N,
                   ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2)) +
            4 * (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2) := by
        calc _ ≤ ∑ q ∈ Q, (4 * ‖divisiblePart N q primeWeight‖ ^ 2 +
                4 * ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2 +
                4 * ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2 +
                4 * ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) := sum_le_sum hpt
          _ = 4 * (∑ q ∈ Q, ‖divisiblePart N q primeWeight‖ ^ 2) +
              4 * (∑ q ∈ Q, ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) +
              4 * (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (smallPrimeChars N q)‖ ^ 2) +
              4 * (∑ q ∈ Q, ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) := by
              simp only [sum_add_distrib, ← mul_sum]
          _ ≤ _ := by
              have s1 := sum_le_sum_of_subset_of_nonneg hQ_sub_band (f := fun q => ‖divisiblePart N q primeWeight‖ ^ 2) (fun _ _ _ => sq_nonneg _)
              have s2 := sum_le_sum_of_subset_of_nonneg hQ_sub_band (f := fun q => ‖charSum primeWeight 0 N q 1 / (q.totient : ℂ)‖ ^ 2) (fun _ _ _ => sq_nonneg _)
              have s3 := sum_le_sum_of_subset_of_nonneg hQ_sub_low (f := fun q => ‖linearCharPiece N q (a q) primeWeight (largePrimeChars N q)‖ ^ 2) (fun _ _ _ => sq_nonneg _)
              linarith
      linarith [hsum, hK₂ N hN2' hN2 a, hK₁ N hN1 hN2 a ha]
    have hhiE := hK₃ N hN3 hN2 a ha
    have h16 : (16 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₆ N hN6
    have hadd : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hscale : 12 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      have hnn := Real.rpow_nonneg hNpos.le ((23 : ℝ) / 12 + δ / 2)
      have hm := mul_le_mul_of_nonneg_right h16 hnn
      linarith
    linarith [hE_split, hhi_prime, hhiE, hQ_bound, hscale]

end CharacterBridge

/-! ### Polylogarithmic Centered-Residue Diagonal Upgrade (Eliminating `N^eps` Divisor Loss) -/

/-- Centered residue mass modulo `q` (matching `Taske29664b1b23b8ad68f5ea5d2`). -/
noncomputable def centeredResidue (c : ℕ → ℂ) (N q r : ℕ) : ℂ :=
  (∑ m ∈ (range N).filter (fun m => Nat.mod m q = r), c m) -
    (∑ m ∈ range N, c m) / (q : ℂ)

/-- Moebius-log long-divisor tail coefficient for arbitrary cutoff `U`. -/
noncomputable def moebiusLogTail (U m : ℕ) : ℂ :=
  ((∑ d ∈ m.divisors.filter (fun d => U < d),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) : ℝ) : ℂ)

private lemma lcm_harmonic_cube_le (Y : ℕ) :
    (∑ d ∈ Icc 1 Y, ∑ e ∈ Icc 1 Y, (1 : ℝ) / (Nat.lcm d e : ℝ)) ≤
      (1 + Real.log (max 1 Y)) ^ 3 := by
  classical
  let I := Icc 1 Y
  let T : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  have hd (d e : ℕ) : (T (d, e)).2.1 * (T (d, e)).1 = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have he (d e : ℕ) : (T (d, e)).2.2 * (T (d, e)).1 = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hrep (d e : ℕ) (hd0 : 0 < d) :
      (T (d, e)).1 * (T (d, e)).2.1 * (T (d, e)).2.2 = Nat.lcm d e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd0)
    calc d.gcd e * ((T (d, e)).1 * (T (d, e)).2.1 * (T (d, e)).2.2)
        = ((T (d, e)).2.1 * (T (d, e)).1) * ((T (d, e)).2.2 * (T (d, e)).1) := by
          dsimp only [T]; ring
      _ = d * e := by rw [hd, he]
      _ = d.gcd e * Nat.lcm d e := (Nat.gcd_mul_lcm d e).symm
  let W : ℕ × ℕ × ℕ → ℝ := fun z => (1 / (z.1 : ℝ)) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))
  have hinj : Function.Injective T := by
    rintro ⟨d, e⟩ ⟨a, b⟩ h
    exact Prod.ext
      (by simpa only [hd] using congrArg (fun z : ℕ × ℕ × ℕ => z.2.1 * z.1) h)
      (by simpa only [he] using congrArg (fun z : ℕ × ℕ × ℕ => z.2.2 * z.1) h)
  have hsub : (I ×ˢ I).image T ⊆ I ×ˢ (I ×ˢ I) := by
    intro z hz
    obtain ⟨⟨d, e⟩, hde, rfl⟩ := mem_image.mp hz
    obtain ⟨hd', he'⟩ := mem_product.mp hde
    obtain ⟨hd1, hdY⟩ := mem_Icc.mp hd'
    obtain ⟨he1, heY⟩ := mem_Icc.mp he'
    have hg := Nat.gcd_pos_of_pos_left e hd1
    have hgd := Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d e)
    have hge := Nat.le_of_dvd he1 (Nat.gcd_dvd_right d e)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg, hgd.trans hdY⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hgd hg, (Nat.div_le_self ..).trans hdY⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hge hg, (Nat.div_le_self ..).trans heY⟩
  have hbound := Finset.sum_le_sum_of_injOn (f := fun z : ℕ × ℕ => (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ))
    (g := W) T hinj.injOn hsub
    (by
      rintro ⟨d, e⟩ hz
      have h := hrep d e (mem_Icc.mp (mem_product.mp hz).1).1
      change 1 / (Nat.lcm d e : ℝ) ≤
        1 / ((T (d, e)).1 : ℝ) * (1 / ((T (d, e)).2.1 : ℝ)) * (1 / ((T (d, e)).2.2 : ℝ))
      rw [← h]
      simp [Nat.cast_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])
    (by intro z _ _; dsimp [W]; positivity)
  have hH : (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (max 1 Y) := by
    by_cases hY : Y = 0
    · simp [I, hY]
    · rw [max_eq_right (by exact_mod_cast (show 1 ≤ Y by omega) : (1 : ℝ) ≤ Y)]
      simpa [I, harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log Y
  calc (∑ d ∈ I, ∑ e ∈ I, (1 : ℝ) / (Nat.lcm d e : ℝ))
      = ∑ z ∈ I ×ˢ I, (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ) :=
        (Finset.sum_product I I (fun z : ℕ × ℕ => (1 : ℝ) / (Nat.lcm z.1 z.2 : ℝ))).symm
    _ ≤ ∑ z ∈ I ×ˢ (I ×ˢ I), W z := hbound
    _ = (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) ^ 3 := by
        simp only [W, Finset.sum_product, Finset.sum_mul, Finset.mul_sum, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (1 + Real.log (max 1 Y)) ^ 3 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hH 3

/-- Exact polylogarithmic second moment of the divisor function:
`sum_{m=1}^Y d(m)^2 <= Y * (1 + log max(1, Y))^3`. -/
theorem divisor_sq_sum_le (Y : ℕ) :
    (∑ m ∈ Icc 1 Y, (m.divisors.card : ℝ) ^ 2) ≤ (Y : ℝ) * (1 + Real.log (max 1 Y)) ^ 3 := by
  classical
  let I := Icc 1 Y
  let P := I ×ˢ I
  let c : ℕ → ℕ × ℕ → ℝ := fun r z => if z.1 ∣ r ∧ z.2 ∣ r then 1 else 0
  have hrep (r : ℕ) (hr : r ∈ I) : (r.divisors.card : ℝ) ^ 2 = ∑ z ∈ P, c r z := by
    obtain ⟨hr0, hrY⟩ := mem_Icc.mp hr
    have hs : P.filter (fun z => z.1 ∣ r ∧ z.2 ∣ r) = r.divisors ×ˢ r.divisors := by
      ext ⟨a, b⟩
      simp only [P, I, mem_filter, mem_product, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ha, hb⟩; exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
      · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos ha hr0, (Nat.le_of_dvd hr0 ha).trans hrY⟩,
          ⟨Nat.pos_of_dvd_of_pos hb hr0, (Nat.le_of_dvd hr0 hb).trans hrY⟩⟩, ha, hb⟩
    simp [c, hs, card_product, pow_two]
  have hcount (z : ℕ × ℕ) (hz : z ∈ P) :
      (∑ r ∈ I, c r z) ≤ (Y : ℝ) * (1 / (Nat.lcm z.1 z.2 : ℝ)) := by
    have hd := (mem_Icc.mp (mem_product.mp hz).1).1
    have he := (mem_Icc.mp (mem_product.mp hz).2).1
    have hinter : (I.filter (fun r => z.1 ∣ r ∧ z.2 ∣ r)).card = Y / Nat.lcm z.1 z.2 := by
      rw [← Nat.card_multiples' Y (Nat.lcm z.1 z.2)]
      congr 1; ext r
      simp only [I, mem_filter, mem_Icc, mem_range, Nat.lcm_dvd_iff]; omega
    have hnum : (∑ r ∈ I, c r z) = ((Y / Nat.lcm z.1 z.2 : ℕ) : ℝ) := by
      simp [c, hinter]
    rw [hnum, mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast Nat.lcm_pos hd he)).mpr
    exact_mod_cast Nat.div_mul_le_self Y (Nat.lcm z.1 z.2)
  calc (∑ r ∈ I, (r.divisors.card : ℝ) ^ 2)
      = ∑ r ∈ I, ∑ z ∈ P, c r z := sum_congr rfl hrep
    _ = ∑ z ∈ P, ∑ r ∈ I, c r z := Finset.sum_comm
    _ ≤ ∑ z ∈ P, (Y : ℝ) * (1 / (Nat.lcm z.1 z.2 : ℝ)) := sum_le_sum hcount
    _ = (Y : ℝ) * (∑ d ∈ I, ∑ e ∈ I, (1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        rw [← mul_sum, Finset.sum_product]
    _ ≤ (Y : ℝ) * (1 + Real.log (max 1 Y)) ^ 3 :=
        mul_le_mul_of_nonneg_left (lcm_harmonic_cube_le Y) (Nat.cast_nonneg Y)

private lemma discrete_parseval_range {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    (∑ a ∈ range q, ‖∑ r ∈ range q, f r * ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ ^ 2) =
      (q : ℝ) * ∑ r ∈ range q, ‖f r‖ ^ 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [Complex.normSq_eq_conj_mul_self, ← RCLike.star_def]
  have hterm (a : ℕ) :
      star (∑ r ∈ range q, f r * ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) *
          (∑ r ∈ range q, f r * ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        ∑ r₁ ∈ range q, ∑ r₂ ∈ range q,
          (star (f r₁) * f r₂) *
            (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * (a : ZMod q)) : ℂ) := by
    rw [star_sum, sum_mul]
    refine sum_congr rfl (fun r₁ _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun r₂ _ => ?_)
    rw [star_mul, star_ePhase]
    have hph : ePhase (-((a : ℝ) * (r₁ : ℝ) / (q : ℝ))) * ePhase ((a : ℝ) * (r₂ : ℝ) / (q : ℝ)) =
        (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * (a : ZMod q)) : ℂ) := by
      have h1 : ePhase ((a : ℝ) * (r₂ : ℝ) / (q : ℝ)) =
          (ZMod.stdAddChar ((r₂ : ZMod q) * (a : ZMod q)) : ℂ) := by
        rw [Conjectures.Goldbach.MultiplicativeLargeSieve_aux.stdAddChar_mul_eq_Ex]
        unfold ePhase Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
        congr 1; push_cast; ring
      have h2 : ePhase (-((a : ℝ) * (r₁ : ℝ) / (q : ℝ))) =
          (ZMod.stdAddChar (-(r₁ : ZMod q) * (a : ZMod q)) : ℂ) := by
        rw [← star_ePhase]
        have he : ePhase ((a : ℝ) * (r₁ : ℝ) / (q : ℝ)) =
            (ZMod.stdAddChar ((r₁ : ZMod q) * (a : ZMod q)) : ℂ) := by
          rw [Conjectures.Goldbach.MultiplicativeLargeSieve_aux.stdAddChar_mul_eq_Ex]
          unfold ePhase Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
          congr 1; push_cast; ring
        rw [he, star_stdAddChar]
        congr 1; ring
      rw [h1, h2, ← AddChar.map_add_eq_mul]
      congr 1; ring
    calc ePhase (-((a : ℝ) * (r₁ : ℝ) / (q : ℝ))) * star (f r₁) *
            (f r₂ * ePhase ((a : ℝ) * (r₂ : ℝ) / (q : ℝ)))
        = (star (f r₁) * f r₂) *
            (ePhase (-((a : ℝ) * (r₁ : ℝ) / (q : ℝ))) * ePhase ((a : ℝ) * (r₂ : ℝ) / (q : ℝ))) := by ring
      _ = _ := by rw [hph]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ r₁ ∈ range q,
      (∑ a ∈ range q, ∑ r₂ ∈ range q,
        (star (f r₁) * f r₂) *
          (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * (a : ZMod q)) : ℂ)) =
      (q : ℂ) * (star (f r₁) * f r₁) := by
    intro r₁ hr₁
    rw [Finset.sum_comm]
    have hinner : ∀ r₂ ∈ range q,
        (∑ a ∈ range q, (star (f r₁) * f r₂) *
          (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * (a : ZMod q)) : ℂ)) =
          if r₂ = r₁ then (q : ℂ) * (star (f r₁) * f r₁) else 0 := by
      intro r₂ hr₂
      rw [← mul_sum]
      have hbij :
          (∑ a ∈ range q, (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * (a : ZMod q)) : ℂ)) =
            ∑ w : ZMod q, (ZMod.stdAddChar (((r₂ : ZMod q) - (r₁ : ZMod q)) * w) : ℂ) := by
        refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (mem_range.mp ha₁),
            ZMod.val_natCast_of_lt (mem_range.mp ha₂)] at h1
        · intro w _
          exact ⟨w.val, mem_range.mpr (ZMod.val_lt w), ZMod.natCast_zmod_val w⟩
        · intro _ _; rfl
      rw [hbij]
      by_cases heq : r₂ = r₁
      · subst heq
        simp [ZMod.card, mul_comm]
      · have hne : (r₂ : ZMod q) - (r₁ : ZMod q) ≠ 0 := by
          intro h0
          have hz : (r₂ : ZMod q) = (r₁ : ZMod q) := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (mem_range.mp hr₂),
            ZMod.val_natCast_of_lt (mem_range.mp hr₁)] at hv
          exact heq hv
        rw [sum_stdAddChar_mul_eq_zero hne, mul_zero]
        simp [heq]
    rw [sum_congr rfl hinner]
    simp [hr₁]
  rw [sum_congr rfl hswap, ← mul_sum]

private lemma prime_centered_diagonal_eq_energy {N q : ℕ} (hq : q.Prime) (c : ℕ → ℂ) :
    (q : ℝ) * (∑ r ∈ range q, ‖centeredResidue c N q r‖ ^ 2) = denominatorEnergy N q c := by
  have hdp := discrete_parseval_range hq.pos (centeredResidue c N q)
  rw [← hdp]
  have hsum0 : (∑ r ∈ range q, centeredResidue c N q r) = 0 := by
    have hmass : (∑ r ∈ range q, ∑ m ∈ (range N).filter (fun m => Nat.mod m q = r), c m) =
        ∑ m ∈ range N, c m :=
      sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq.pos)) _
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
    unfold centeredResidue
    rw [sum_sub_distrib, hmass, sum_const, card_range, nsmul_eq_mul]
    field_simp [hqc]
    simp
  have hmode (a : ℕ) (ha : a.Coprime q) :
      (∑ r ∈ range q, centeredResidue c N q r * ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        expSum N c ((a : ℝ) / (q : ℝ)) := by
    have hne : (a : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
      exact hq.ne_one (Nat.eq_one_of_dvd_one (ha.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hdvd))
    have hz_sum : (∑ r ∈ range q, ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) = 0 := by
      have : NeZero q := ⟨hq.ne_zero⟩
      have hbij : (∑ r ∈ range q, ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
          ∑ w : ZMod q, (ZMod.stdAddChar ((a : ZMod q) * w) : ℂ) := by
        refine Finset.sum_bij (fun r _ => (r : ZMod q)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (mem_range.mp hr₁),
            ZMod.val_natCast_of_lt (mem_range.mp hr₂)] at hv
        · intro w _; exact ⟨w.val, mem_range.mpr (ZMod.val_lt w), ZMod.natCast_zmod_val w⟩
        · intro r _
          rw [mul_comm (a : ZMod q), Conjectures.Goldbach.MultiplicativeLargeSieve_aux.stdAddChar_mul_eq_Ex]
          unfold ePhase Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
          congr 1; push_cast; ring
      rw [hbij]
      exact sum_stdAddChar_mul_eq_zero hne
    unfold centeredResidue
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hz_sum, mul_zero, sub_zero]
    have hgroup :
        (∑ r ∈ range q, (∑ m ∈ (range N).filter (fun m => Nat.mod m q = r), c m) *
            ePhase ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
          ∑ m ∈ range N, c m * ePhase ((a : ℝ) * (Nat.mod m q : ℝ) / (q : ℝ)) := by
      calc _ = ∑ r ∈ range q, ∑ m ∈ (range N).filter (fun m => Nat.mod m q = r),
              c m * ePhase ((a : ℝ) * (Nat.mod m q : ℝ) / (q : ℝ)) := by
            refine sum_congr rfl (fun r _ => ?_)
            rw [sum_mul]
            refine sum_congr rfl (fun m hm => by rw [(mem_filter.mp hm).2])
        _ = _ := sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq.pos)) _
    rw [hgroup]
    unfold expSum
    refine sum_congr rfl (fun m _ => ?_)
    have hdiv : (m : ℝ) = (Nat.mod m q : ℝ) + (m / q : ℕ) * (q : ℝ) := by
      have := Nat.mod_add_div m q
      have hcast : ((Nat.mod m q + q * (m / q) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hph : ePhase ((a : ℝ) * (Nat.mod m q : ℝ) / (q : ℝ)) =
        Complex.exp (((2 * Real.pi * (m : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      have harg : (m : ℝ) * ((a : ℝ) / (q : ℝ)) =
          (a : ℝ) * (Nat.mod m q : ℝ) / (q : ℝ) + ((a * (m / q) : ℕ) : ℝ) := by
        rw [hdiv]; push_cast; field_simp [hq_pos.ne']
      have he : ePhase ((m : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ePhase ((a : ℝ) * (Nat.mod m q : ℝ) / (q : ℝ)) := by
        rw [harg, ePhase_add, ePhase_nat, mul_one]
      rw [← he]
      unfold ePhase
      congr 1; push_cast; ring
    rw [hph]
  unfold denominatorEnergy numerators
  rw [sum_filter]
  refine sum_congr rfl (fun a ha => ?_)
  by_cases hcop : a.Coprime q
  · rw [ite_eq_left hcop, hmode a hcop]
  · have ha0 : a = 0 := by
      by_contra hne
      exact hcop (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (mem_range.mp ha))).symm
    subst ha0
    have hnot : ¬ Nat.Coprime 0 q := hcop
    simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div]
    have he0 : ePhase 0 = 1 := by unfold ePhase; simp
    simp only [he0, mul_one, hsum0, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Explicit polylogarithmic centered-residue diagonal bound upgrading
`Taske29664b1b23b8ad68f5ea5d2` from `N^(3/2 + eps)` to `O(N^(3/2) log^5 N)` uniformly
for every cutoff `U` and every `N >= 2`, with zero `N^eps` divisor loss. -/
theorem centered_residue_diagonal_polylog (N U : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, ∑ r ∈ range q, ‖centeredResidue (moebiusLogTail U) N q r‖ ^ 2) ≤
      2 * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ) *
        (Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hl2 : (∑ m ∈ range N, ‖moebiusLogTail U m‖ ^ 2) ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 := by
    have hrange : range N = insert 0 (Icc 1 (N - 1)) := by
      ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp)]
    have h0 : ‖moebiusLogTail U 0‖ ^ 2 = 0 := by simp [moebiusLogTail]
    rw [h0, zero_add]
    have hpt (m : ℕ) (hm : m ∈ Icc 1 (N - 1)) :
        ‖moebiusLogTail U m‖ ^ 2 ≤ (m.divisors.card : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
      have hmN : m < N := by have := (mem_Icc.mp hm).2; omega
      have hnorm : ‖moebiusLogTail U m‖ ≤ (m.divisors.card : ℝ) * Real.log (N : ℝ) := by
        unfold moebiusLogTail
        rw [Complex.norm_real]
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _d ∈ m.divisors.filter (fun d => U < d), Real.log (N : ℝ) := by
              refine sum_le_sum (fun d hd => ?_)
              have hdvd := Nat.mem_divisors.mp (mem_filter.mp hd).1
              have hmpos := Nat.pos_of_ne_zero hdvd.2
              have hdpos := Nat.pos_of_dvd_of_pos hdvd.1 hmpos
              have hdN : d ≤ N := (Nat.le_of_dvd hmpos hdvd.1).trans hmN.le
              have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
              have hdlog0 : 0 ≤ Real.log (d : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
              have hdlog : Real.log (d : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hdN)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdlog0]
              exact (mul_le_mul_of_nonneg_right hmu hdlog0).trans (by simpa using hdlog)
          _ = ((m.divisors.filter (fun d => U < d)).card : ℝ) * Real.log (N : ℝ) := by simp
          _ ≤ (m.divisors.card : ℝ) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hlog
      calc ‖moebiusLogTail U m‖ ^ 2
          ≤ ((m.divisors.card : ℝ) * Real.log (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (m.divisors.card : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 := mul_pow _ _ 2
    have hdiv_sq := divisor_sq_sum_le (N - 1)
    have hmax_le : (1 + Real.log (max 1 ((N - 1 : ℕ) : ℝ))) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 3 := by
      apply pow_le_pow_left₀
      · have : (1 : ℝ) ≤ max 1 ((N - 1 : ℕ) : ℝ) := le_max_left _ _
        linarith [Real.log_nonneg this]
      · have hle : max 1 ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
          max_le (by exact_mod_cast (show 1 ≤ N by omega))
            (by exact_mod_cast (show N - 1 ≤ N by omega))
        linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle]
    have hmax_nn : 0 ≤ (1 + Real.log (max 1 ((N - 1 : ℕ) : ℝ))) ^ 3 := by
      have : 0 ≤ Real.log (max 1 ((N - 1 : ℕ) : ℝ)) := Real.log_nonneg (le_max_left _ _)
      positivity
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 1 ≤ N by omega)
    calc (∑ m ∈ Icc 1 (N - 1), ‖moebiusLogTail U m‖ ^ 2)
        ≤ ∑ m ∈ Icc 1 (N - 1), (m.divisors.card : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
          sum_le_sum hpt
      _ = (∑ m ∈ Icc 1 (N - 1), (m.divisors.card : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2 :=
          (sum_mul ..).symm
      _ ≤ (((N - 1 : ℕ) : ℝ) * (1 + Real.log (max 1 ((N - 1 : ℕ) : ℝ))) ^ 3) *
            (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv_sq (sq_nonneg _)
      _ ≤ ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) * (Real.log (N : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hN1_le hmax_le hmax_nn hNpos.le) (sq_nonneg _)
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 := by ring
  have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt (moebiusLogTail U)
  have hphase (k : ℕ) (x : ℝ) : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
  have hfull : (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q (moebiusLogTail U)) ≤
      ((Real.pi + 1) * (N : ℝ)) * ∑ m ∈ range N, ‖moebiusLogTail U m‖ ^ 2 := by
    have hs : (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q (moebiusLogTail U)) ≤
        (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖moebiusLogTail U m‖ ^ 2 := by
      simpa only [denominatorEnergy, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range,
        hphase] using hsieve
    have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _))
  have hband_sub : band N ⊆ Icc 1 N.sqrt := fun q hq => by
    obtain ⟨h2, hQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨by omega, hQ⟩
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) / 2 := by positivity
  apply (mul_le_mul_iff_of_pos_left hsqrt_pos).mp
  have hN32 : (Real.sqrt (N : ℝ) / 2) * (2 * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ)) =
      ((Real.pi + 1) * (N : ℝ)) * (N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, sq]
    linear_combination (Real.pi + 1) * h1
  calc (Real.sqrt (N : ℝ) / 2) *
        (∑ q ∈ band N, ∑ r ∈ range q, ‖centeredResidue (moebiusLogTail U) N q r‖ ^ 2)
      = ∑ q ∈ band N, (Real.sqrt (N : ℝ) / 2) *
          (∑ r ∈ range q, ‖centeredResidue (moebiusLogTail U) N q r‖ ^ 2) := mul_sum ..
    _ ≤ ∑ q ∈ band N, (q : ℝ) * (∑ r ∈ range q, ‖centeredResidue (moebiusLogTail U) N q r‖ ^ 2) := by
        refine sum_le_sum (fun q hq => ?_)
        have hq4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.1.pos
        have hq_ge : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
          have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
          linarith
        exact mul_le_mul_of_nonneg_right hq_ge (sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ q ∈ band N, denominatorEnergy N q (moebiusLogTail U) :=
        sum_congr rfl (fun q hq => prime_centered_diagonal_eq_energy (mem_filter.mp hq).2.1 _)
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q (moebiusLogTail U) :=
        sum_le_sum_of_subset_of_nonneg hband_sub (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ((Real.pi + 1) * (N : ℝ)) * ∑ m ∈ range N, ‖moebiusLogTail U m‖ ^ 2 := hfull
    _ ≤ ((Real.pi + 1) * (N : ℝ)) *
          ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = (Real.sqrt (N : ℝ) / 2) *
          (2 * (Real.pi + 1) * (N : ℝ) ^ (3 / 2 : ℝ) *
            (Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3) := by
        have hmul := congrArg (fun x => x * ((Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3)) hN32
        linarith

end GoldbachResonanceAndBarrier
