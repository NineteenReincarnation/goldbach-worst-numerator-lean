import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Goldbach.WorstNumeratorQuadraticMean
import Conjectures.Goldbach.VaughanBandTailReduction
import Conjectures.Goldbach.DispersionSpikeReduction
import Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b
import Conjectures.Cuts.Task62d5ff312e34770dc228a989

/-!
# Cross-Modulus Rational Resonance, Phase-Preserving Character Expansions, and Parametric Dilated-Prime Reductions

This module extends `VaughanBandTailReduction.lean` and `DispersionSpikeReduction.lean`
along three independent analytic directions for `L-goldbach-worst-numerator-quadratic-mean`:

1. Direction A (Cross-Modulus Rational Resonance, Dirichlet Major-Minor Splitting, and Discrete
   Gallagher Cluster Transfer):
   - Unconditional mod-1 separation `1 / N` of distinct-modulus fractions `a q / q` and
     exclusion zone `1 / (r * sqrt N)` around any small-denominator rational `b / r` (`r < q`).
   - Arc packing bound `|arcBand| <= 2 * Δ * N + 1` and unconditional elimination of every
     narrow arc of radius `Δ <= N ^ (-41 / 60)` via `Task4251c7d2ab587801b0b6fa1b`.
   - Self-contained Discrete Gallagher Lemma transferring any local arc integral to short-interval
     window variance, plus exact local cluster-to-short-interval transfer and Ramanujan main-term
     subtraction (`O((r / phi(r))^2 * N^(3/2))`).
   - Concrete specialization to `a q = 1` linking the constant-numerator quadratic mean directly
     to centered short-interval prime variance at window `H = floor(sqrt N / 6)`.
   - Pigeonhole Dirichlet approximation theorem and lossless major-minor cluster decomposition
     of `band N` and `lowBand N`.

2. Direction B (Phase-Preserving Gauss-Sum Character Expansion, GRH Triangle Barrier, and
   Bilinear `L^1` vs `L^2` Duality):
   - Exact Gauss-sum expansion of `expSum N c (a / q)` for prime `q` and coprime `a`, splitting
     the principal character term and `phasePreservingCharSum`.
   - Exact Parseval identity for `denominatorEnergy` separating principal and nonprincipal characters,
     formalizing the phase-destroying `L^1` character-triangle lower bound (`>= sqrt(q) / phi(q)`
     times the quadratic mean, exceeding `N^(3/4) / log^2 N` even under GRH) and the Cauchy-Schwarz
     ceiling (`O(q)` times the character energy).
   - Lossless equivalence `phase_preserving_char_reduction_iff` reducing the frozen target to
     `phasePreservingCharSum` over `lowBand N`.
   - Exact Gauss-sum expansion and lossless equivalence `doublePrimeTail_char_reduction_iff` for the
     Vaughan bilinear tail `doublePrimeTail N`.
   - Exact prime-outer-sum swapping and `L^1` vs `L^2` duality criterion
     `doublePrimeTail_l1_criterion_suffices` reducing the target to an `O(N^(11/12 + δ))` mean
     modulus bound on the inner dilated-prime exponential sum.

3. Direction C (Cutoff-Free Dilated Primes, Parametric Chebyshev Cancellation, and Well-Spaced
   Dyadic Resonance Elimination):
   - Exact decomposition `doublePrimeTail_eq_dilated_sub_rectangle` removing the lower prime cutoff
     `p > floor(N^(17/24))` via an elementary pointwise bound `shortPrimeRectangle_pointwise_bound`,
     giving the lossless equivalence `dilatedPrimeSum_reduction_iff`.
   - Parametric Chebyshev-identity cancellation `parametric_dilated_prime_cancellation` establishing
     exact `O(N^(11/6 + δ))` quadratic-mean cancellation at `K = floor(N^(1/3))`
     (`cube_root_dilated_prime_energy_eventually`, saving a full `N^(1/12)` below `N^(23/12)`)
     and pure middle-band cancellation for arbitrary `1 <= K1 <= K2 <= N`
     (`middle_dilated_band_cancellation`, covering `N^(7/24) < k <= N^(5/12)`).
   - Self-contained arbitrary-spacing analytic large sieve `well_spaced_large_sieve` with explicit
     constant `(pi * N + 1 / δ) * sum ||c m||^2` and exact discrete Fourier indicator separation
     `indicator_le_eq_discrete_fourier`.
   - Sharp dyadic well-spaced bound `dyadic_doublePrimeTail_well_spaced_bound` and asymptotic
     target-breaking theorem `dyadic_well_spaced_breaks_target_eventually`, proving that every
     dyadic slice `M in [N^(1/12), N^(7/24)]` whose dilated fractions `a q * k / q mod 1` are
     `N^(-11/12)`-well-spaced strictly beats `N^(23/12 + δ)` unconditionally.
-/

namespace GoldbachAstraProgress

open Finset Filter MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open OAI.Problem337.RealPhase
open GoldbachVaughanProgress

/-! ## Section 1: Direction A — Mod-1 Separation, Discrete Gallagher, and Rational Clusters -/

lemma expSum_eq_Ex (N : ℕ) (c : ℕ → ℂ) (x : ℝ) :
    expSum N c x = ∑ m ∈ range N, c m * Ex ((m : ℝ) * x) := by
  unfold expSum Ex
  refine sum_congr rfl fun m _ => ?_
  congr 2
  push_cast
  ring

lemma expSum_periodic_int (N : ℕ) (c : ℕ → ℂ) (x : ℝ) (k : ℤ) :
    expSum N c (x + k) = expSum N c x := by
  rw [expSum_eq_Ex, expSum_eq_Ex]
  refine sum_congr rfl fun m _ => ?_
  have h1 : (m : ℝ) * (x + (k : ℝ)) = (m : ℝ) * x + (((m : ℤ) * k : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1, Ex_add, Ex_int, mul_one]

private lemma one_le_abs_int_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have hR : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h
  simpa [Int.cast_abs] using hR

lemma integerDistance_le_abs_sub_int (x : ℝ) (k : ℤ) :
    integerDistance x ≤ |x - (k : ℝ)| := by
  unfold integerDistance
  have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  rcases eq_or_ne k (round x) with rfl | hne
  · exact le_rfl
  have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
    have h := one_le_abs_int_of_ne_zero (sub_ne_zero.mpr hne.symm)
    simpa [Int.cast_sub] using h
  have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
    have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
    rw [heq]
    have hsub := abs_sub (x - (k : ℝ)) (x - (round x : ℝ))
    linarith
  linarith

lemma integerDistance_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    integerDistance x = |x| := by
  have hle : integerDistance x ≤ |x| := by
    simpa using integerDistance_le_abs_sub_int x 0
  have hge : |x| ≤ integerDistance x := by
    unfold integerDistance
    rcases eq_or_ne (round x) 0 with h0 | hne
    · simp [h0]
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := one_le_abs_int_of_ne_zero hne
    have htri : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
      have h := abs_sub x (x - (round x : ℝ))
      simpa [sub_sub_cancel] using h
    linarith
  exact le_antisymm hle hge

lemma band_q_pos {N q : ℕ} (hq : q ∈ band N) : 0 < q :=
  (mem_filter.mp hq).2.1.pos

lemma band_q_sq_le {N q : ℕ} (hq : q ∈ band N) : q ^ 2 ≤ N := by
  have hsq : q ≤ N.sqrt := (mem_Icc.mp (mem_filter.mp hq).1).2
  simpa [pow_two] using Nat.le_sqrt.mp hsq

/-- Distinct prime moduli in `band N` produce reduced fractions that are `1 / N`-separated
modulo `1` regardless of the numerator map `a`. -/
theorem band_fraction_sep {N q₁ q₂ : ℕ} (hq₁ : q₁ ∈ band N) (hq₂ : q₂ ∈ band N)
    (hne : q₁ ≠ q₂) (a : ℕ → ℕ) (ha : reduced a) :
    (1 : ℝ) / (N : ℝ) ≤ integerDistance ((a q₁ : ℝ) / q₁ - (a q₂ : ℝ) / q₂) := by
  have hp₁ : Nat.Prime q₁ := (mem_filter.mp hq₁).2.1
  have hp₂ : Nat.Prime q₂ := (mem_filter.mp hq₂).2.1
  have hcop₁ : Nat.Coprime (a q₁) q₁ := (ha q₁ hp₁).2
  have hq₁pos : (0 : ℝ) < q₁ := Nat.cast_pos.2 hp₁.pos
  have hq₂pos : (0 : ℝ) < q₂ := Nat.cast_pos.2 hp₂.pos
  set k : ℤ := round ((a q₁ : ℝ) / q₁ - (a q₂ : ℝ) / q₂)
  set num : ℤ := (a q₁ : ℤ) * q₂ - (a q₂ : ℤ) * q₁ - k * q₁ * q₂
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hdvdZ : (q₁ : ℤ) ∣ (a q₁ : ℤ) * q₂ := by
      refine ⟨(a q₂ : ℤ) + k * q₂, ?_⟩
      linarith
    have hdvdN : q₁ ∣ a q₁ * q₂ := Int.natCast_dvd_natCast.mp (by simpa using hdvdZ)
    have hq₁q₂ : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left hdvdN
    rcases hp₂.eq_one_or_self_of_dvd q₁ hq₁q₂ with h1 | heq
    · exact hp₁.ne_one h1
    · exact hne heq
  have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := one_le_abs_int_of_ne_zero hnum_ne
  have hrew : (a q₁ : ℝ) / q₁ - (a q₂ : ℝ) / q₂ - (k : ℝ) = (num : ℝ) / ((q₁ : ℝ) * q₂) := by
    dsimp [num]
    push_cast
    field_simp
  have hprod : (q₁ : ℝ) * q₂ ≤ (N : ℝ) := by
    have h1 : q₁ ≤ N.sqrt := (mem_Icc.mp (mem_filter.mp hq₁).1).2
    have h2 : q₂ ≤ N.sqrt := (mem_Icc.mp (mem_filter.mp hq₂).1).2
    have hm : q₁ * q₂ ≤ N := (Nat.mul_le_mul h1 h2).trans (Nat.sqrt_le N)
    exact_mod_cast hm
  unfold integerDistance
  change (1 : ℝ) / (N : ℝ) ≤ |(a q₁ : ℝ) / q₁ - (a q₂ : ℝ) / q₂ - (k : ℝ)|
  rw [hrew, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
  calc
    (1 : ℝ) / (N : ℝ) ≤ 1 / ((q₁ : ℝ) * q₂) :=
      one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hprod
    _ ≤ |(num : ℝ)| / ((q₁ : ℝ) * q₂) :=
      div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁pos hq₂pos).le

/-- Unconditional exclusion zone around small denominators: for any `q ∈ band N` and any
rational `b / r` with `1 ≤ r < q`, the fraction `a q / q` stays at mod-1 distance at least
`1 / (r * q) ≥ 1 / (r * sqrt N)` from `b / r`. -/
theorem band_rational_cluster_gap {N q r : ℕ} (hq : q ∈ band N)
    (hrpos : 0 < r) (hrq : r < q) (b : ℤ) (a : ℕ → ℕ) (ha : reduced a) :
    (1 : ℝ) / ((r : ℝ) * Real.sqrt N) ≤
      (1 : ℝ) / ((r : ℝ) * q) ∧
    (1 : ℝ) / ((r : ℝ) * q) ≤ integerDistance ((a q : ℝ) / q - (b : ℝ) / r) := by
  have hp : Nat.Prime q := (mem_filter.mp hq).2.1
  have hcop : Nat.Coprime (a q) q := (ha q hp).2
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hp.pos
  have hrposR : (0 : ℝ) < r := Nat.cast_pos.2 hrpos
  have hqsqrt : (q : ℝ) ≤ Real.sqrt N := by
    have h1 : q ≤ N.sqrt := (mem_Icc.mp (mem_filter.mp hq).1).2
    exact (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast h1).trans Real.nat_sqrt_le_real_sqrt
  constructor
  · exact one_div_le_one_div_of_le (mul_pos hrposR hqpos)
      (mul_le_mul_of_nonneg_left hqsqrt hrposR.le)
  · set k : ℤ := round ((a q : ℝ) / q - (b : ℝ) / r)
    set num : ℤ := (a q : ℤ) * r - b * q - k * r * q
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdvdZ : (q : ℤ) ∣ (a q : ℤ) * r := by
        refine ⟨b + k * r, ?_⟩
        linarith
      have hdvdN : q ∣ a q * r := Int.natCast_dvd_natCast.mp (by simpa using hdvdZ)
      have hqr : q ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvdN
      exact Nat.not_dvd_of_pos_of_lt hrpos hrq hqr
    have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := one_le_abs_int_of_ne_zero hnum_ne
    have hrew : (a q : ℝ) / q - (b : ℝ) / r - (k : ℝ) = (num : ℝ) / ((r : ℝ) * q) := by
      dsimp [num]
      push_cast
      field_simp
    unfold integerDistance
    change (1 : ℝ) / ((r : ℝ) * q) ≤ |(a q : ℝ) / q - (b : ℝ) / r - (k : ℝ)|
    rw [hrew, abs_div, abs_of_pos (mul_pos hrposR hqpos)]
    exact div_le_div_of_nonneg_right hnum_ge (mul_pos hrposR hqpos).le

/-- The subset of `band N` whose reduced fractions `a q / q` lie within mod-1 distance `Δ` of `α₀`. -/
noncomputable def arcBand (N : ℕ) (a : ℕ → ℕ) (α₀ Δ : ℝ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q => integerDistance ((a q : ℝ) / q - α₀) ≤ Δ)

/-- Centered mod-1 offset `u(q) ∈ [-1/2, 1/2]` of `a q / q` relative to `α₀`. -/
noncomputable def arcOffset (a : ℕ → ℕ) (α₀ : ℝ) (q : ℕ) : ℝ :=
  ((a q : ℝ) / q - α₀) - (round ((a q : ℝ) / q - α₀) : ℝ)

lemma abs_arcOffset_eq (a : ℕ → ℕ) (α₀ : ℝ) (q : ℕ) :
    |arcOffset a α₀ q| = integerDistance ((a q : ℝ) / q - α₀) := rfl

lemma arcOffset_sep {N q₁ q₂ : ℕ} (hq₁ : q₁ ∈ band N) (hq₂ : q₂ ∈ band N)
    (hne : q₁ ≠ q₂) (a : ℕ → ℕ) (ha : reduced a) (α₀ : ℝ) :
    (1 : ℝ) / (N : ℝ) ≤ |arcOffset a α₀ q₁ - arcOffset a α₀ q₂| := by
  set k₁ : ℤ := round ((a q₁ : ℝ) / q₁ - α₀)
  set k₂ : ℤ := round ((a q₂ : ℝ) / q₂ - α₀)
  have hrew : arcOffset a α₀ q₁ - arcOffset a α₀ q₂ =
      ((a q₁ : ℝ) / q₁ - (a q₂ : ℝ) / q₂) - ((k₁ - k₂ : ℤ) : ℝ) := by
    unfold arcOffset
    push_cast
    ring
  rw [hrew]
  exact (band_fraction_sep hq₁ hq₂ hne a ha).trans (integerDistance_le_abs_sub_int _ _)

lemma arcOffset_injOn {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ) (ha : reduced a) (α₀ : ℝ) :
    Set.InjOn (arcOffset a α₀) (band N : Set ℕ) := by
  intro q₁ hq₁ q₂ hq₂ heq
  by_contra hne
  have hsep := arcOffset_sep (Finset.mem_coe.mp hq₁) (Finset.mem_coe.mp hq₂) hne a ha α₀
  rw [heq, sub_self, abs_zero] at hsep
  have hpos : (0 : ℝ) < (1 : ℝ) / (N : ℝ) := by positivity
  linarith

/-- No band modulus `q > r` can lie in a small-denominator cluster of radius `< 1 / (r * sqrt N)`. -/
theorem small_denom_cluster_empty_of_tiny_radius {N r : ℕ} (hrpos : 0 < r)
    (hr_small : 2 * r < N.sqrt) (b : ℤ) (a : ℕ → ℕ) (ha : reduced a)
    {Δ : ℝ} (hΔ : Δ < 1 / ((r : ℝ) * Real.sqrt N)) :
    arcBand N a ((b : ℝ) / r) Δ = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hqB, hle⟩ := mem_filter.mp hq
  have h4 : N ≤ 4 * q ^ 2 := (mem_filter.mp hqB).2.2
  have hrq : r < q := by
    by_contra! hqr
    have hsq : N.sqrt ^ 2 ≤ N := Nat.sqrt_le' N
    have h1 : (2 * r + 1) ^ 2 ≤ N.sqrt ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 4 * q ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    nlinarith
  have hgap := (band_rational_cluster_gap hqB hrpos hrq b a ha).1.trans
    (band_rational_cluster_gap hqB hrpos hrq b a ha).2
  linarith

/-- Packing bound on any mod-1 arc: at most `2 * Δ * N + 1` band moduli can fall inside
an arc of half-width `Δ ≥ 0`. -/
theorem arcBand_card_le {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ) (ha : reduced a)
    (α₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((arcBand N a α₀ Δ).card : ℝ) ≤ 2 * Δ * (N : ℝ) + 1 := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set Q := arcBand N a α₀ Δ
  set δ : ℝ := 1 / (N : ℝ)
  have hδpos : 0 < δ := by positivity
  set X : Finset ℝ := Q.image (arcOffset a α₀)
  have hinj : Set.InjOn (arcOffset a α₀) (Q : Set ℕ) :=
    (arcOffset_injOn hN a ha α₀).mono (fun q hq => Finset.mem_coe.mpr (mem_filter.mp hq).1)
  have hcard : X.card = Q.card := card_image_of_injOn hinj
  have hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → δ ≤ |u - v| := by
    intro u hu v hv huv
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp hu
    obtain ⟨q₂, hq₂, rfl⟩ := mem_image.mp hv
    have hne : q₁ ≠ q₂ := fun h => huv (by rw [h])
    exact arcOffset_sep (mem_filter.mp hq₁).1 (mem_filter.mp hq₂).1 hne a ha α₀
  have hbd : ∀ u ∈ X, (-Δ - δ / 2) + δ / 2 ≤ u ∧ u ≤ (Δ + δ / 2) - δ / 2 := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    have hle : |arcOffset a α₀ q| ≤ Δ := (mem_filter.mp hq).2
    have habs := abs_le.mp hle
    constructor <;> linarith
  have hwin := sum_windows_le (fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one)
    δ hδpos X (-Δ - δ / 2) (Δ + δ / 2) hsep hbd (by linarith)
  have hlhs : (∑ u ∈ X, ∫ _t in (u - δ / 2)..(u + δ / 2), (1 : ℝ)) = (Q.card : ℝ) * δ := by
    have hterm : ∀ u ∈ X, (∫ _t in (u - δ / 2)..(u + δ / 2), (1 : ℝ)) = δ := by
      intro u _
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hcard]
  have hrhs : (∫ _t in (-Δ - δ / 2)..(Δ + δ / 2), (1 : ℝ)) = 2 * Δ + δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [hlhs, hrhs] at hwin
  have hmul : (Q.card : ℝ) * (1 / (N : ℝ)) * (N : ℝ) ≤ (2 * Δ + 1 / (N : ℝ)) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hwin hNpos.le
  have h1 : (Q.card : ℝ) * (1 / (N : ℝ)) * (N : ℝ) = (Q.card : ℝ) := by field_simp
  have h2 : (2 * Δ + 1 / (N : ℝ)) * (N : ℝ) = 2 * Δ * (N : ℝ) + 1 := by field_simp
  linarith

/-- Unconditional elimination of every narrow arc of radius `N ^ (-41 / 60)`:
combining `arcBand_card_le` with `Task4251c7d2ab587801b0b6fa1b` bounds its quadratic mean
by `N ^ (23 / 12 + η)` uniformly over all centers `α₀ ∈ ℝ` and all reduced maps `a`. -/
theorem narrow_arc_energy_eventually (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a → ∀ α₀ : ℝ,
      (∑ q ∈ arcBand N a α₀ ((N : ℝ) ^ (-(41 / 60 : ℝ))),
        ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨K₁, hK₁⟩ := Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b (η / 4) hη4
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη2).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3 : ℝ)))
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN hN2 a ha α₀
  have hNK₁ : K₁ ≤ N := (le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN
  have hNK₂ : K₂ ≤ N := (le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set Δ : ℝ := (N : ℝ) ^ (-(41 / 60 : ℝ))
  have hΔ0 : 0 ≤ Δ := Real.rpow_nonneg hNpos.le _
  have hcard := arcBand_card_le (show 1 ≤ N by omega) a ha α₀ hΔ0
  have hprod : Δ * (N : ℝ) = (N : ℝ) ^ (19 / 60 : ℝ) := by
    dsimp [Δ]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ (19 / 60 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hcard3 : ((arcBand N a α₀ Δ).card : ℝ) ≤ 3 * (N : ℝ) ^ (19 / 60 : ℝ) := by
    rw [mul_assoc, hprod] at hcard
    linarith
  have hpt : ∀ q ∈ arcBand N a α₀ Δ,
      ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤ (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by
    intro q hq
    have hqB : q ∈ band N := (mem_filter.mp hq).1
    have hp : Nat.Prime q := (mem_filter.mp hqB).2.1
    have hqsq : q ^ 2 ≤ N := band_q_sq_le hqB
    have h4 : N ≤ 4 * q ^ 2 := (mem_filter.mp hqB).2.2
    obtain ⟨hlt, hcop⟩ := ha q hp
    have hv := hK₁ N q (a q) hNK₁ hN2 hp hqsq h4 hlt hcop ((a q : ℝ) / q) (by
      rw [sub_self, abs_zero]; positivity)
    have hsq : ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤ ((N : ℝ) ^ (4 / 5 + η / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv 2
    have heq : ((N : ℝ) ^ (4 / 5 + η / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hNpos.le]
      congr 1; push_cast; ring
    rwa [heq] at hsq
  have h3 : (3 : ℝ) ≤ (N : ℝ) ^ (η / 2) := hK₂ N hNK₂
  have hexp : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) =
      (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  calc
    (∑ q ∈ arcBand N a α₀ Δ, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ _q ∈ arcBand N a α₀ Δ, (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := sum_le_sum hpt
    _ = ((arcBand N a α₀ Δ).card : ℝ) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by simp
    _ ≤ (3 * (N : ℝ) ^ (19 / 60 : ℝ)) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard3 (Real.rpow_nonneg hNpos.le _)
    _ ≤ ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (19 / 60 : ℝ)) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNpos.le _))
            (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + η) := hexp

/-- Short-interval window variance of a twisted sequence `m ↦ c m * Ex (m * α₀)` over windows
of integer length `H`. -/
noncomputable def shortIntervalVariance (N H : ℕ) (c : ℕ → ℂ) (α₀ : ℝ) : ℝ :=
  ∑ n ∈ range (N + H),
    ‖∑ m ∈ (range N).filter (fun m => m ≤ n ∧ n < m + H),
      c m * Ex ((m : ℝ) * α₀)‖ ^ 2

private lemma norm_Ex_sub_one (θ : ℝ) : ‖Ex θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : Ex θ - 1 = Ex (θ / 2) * (Ex (θ / 2) - Ex (-(θ / 2))) := by
    rw [mul_sub, ← Ex_add, ← Ex_add]
    have ha : θ / 2 + θ / 2 = θ := by ring
    have hb : θ / 2 + -(θ / 2) = 0 := by ring
    rw [ha, hb]
    have h0 : Ex 0 = 1 := by simpa using Ex_int 0
    rw [h0]
  have h2 : Ex (θ / 2) - Ex (-(θ / 2)) = (2 * Real.sin (Real.pi * θ) : ℝ) * Complex.I := by
    unfold Ex
    have hp : (((2 * Real.pi * (θ / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hm : (((2 * Real.pi * (-(θ / 2)) : ℝ) : ℂ) * Complex.I) = -(((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hp, hm, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    set z : ℂ := ((Real.pi * θ : ℝ) : ℂ)
    have hsq : (Complex.cos z + Complex.sin z * Complex.I) *
        (Complex.cos z - Complex.sin z * Complex.I) = 1 := by
      have hcs : Complex.cos z ^ 2 + Complex.sin z ^ 2 = 1 := Complex.cos_sq_add_sin_sq z
      linear_combination hcs - Complex.sin z ^ 2 * Complex.I_sq
    have hinv : (Complex.cos z + Complex.sin z * Complex.I)⁻¹ =
        Complex.cos z - Complex.sin z * Complex.I := inv_eq_of_mul_eq_one_right hsq
    rw [hinv]
    have hs : Complex.sin z = (Real.sin (Real.pi * θ) : ℂ) := by
      dsimp [z]; exact (Complex.ofReal_sin (Real.pi * θ)).symm
    rw [hs]
    push_cast
    ring
  rw [h1, norm_mul, norm_Ex, one_mul, h2, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma norm_boxKernel_ge {H : ℕ} (hH : 1 ≤ H) {u : ℝ} (hu : |u| ≤ 1 / (2 * (H : ℝ))) :
    (2 * (H : ℝ)) / Real.pi ≤ ‖∑ h ∈ range H, Ex ((h : ℝ) * u)‖ := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  by_cases hu0 : u = 0
  · subst hu0
    have hsum : (∑ h ∈ range H, Ex ((h : ℝ) * 0)) = (H : ℂ) := by
      have h0 : Ex 0 = 1 := by simpa using Ex_int 0
      simp [h0]
    rw [hsum, Complex.norm_natCast]
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  · have huabs : 0 < |u| := abs_pos.mpr hu0
    have hHu : |(H : ℝ) * u| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hHpos]
      have h := mul_le_mul_of_nonneg_left hu hHpos.le
      have heq : (H : ℝ) * (1 / (2 * (H : ℝ))) = 1 / 2 := by field_simp
      linarith
    have hu_half : |u| ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have : 1 / (2 * (H : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hu.trans this
    have hgeom : (∑ h ∈ range H, Ex ((h : ℝ) * u)) * (Ex u - 1) = Ex ((H : ℝ) * u) - 1 := by
      have hpow : ∀ h : ℕ, Ex ((h : ℝ) * u) = (Ex u) ^ h := by
        intro h
        induction h with
        | zero => simpa using Ex_int 0
        | succ m ih =>
            rw [Nat.cast_succ, add_mul, one_mul, Ex_add, ih, pow_succ]
      simp_rw [hpow]
      exact geom_sum_mul (Ex u) H
    have hnorm := congrArg norm hgeom
    rw [norm_mul, norm_Ex_sub_one, norm_Ex_sub_one] at hnorm
    have hsin_low : 2 * |(H : ℝ) * u| ≤ |Real.sin (Real.pi * ((H : ℝ) * u))| := by
      rw [← integerDistance_eq_abs_of_le_half hHu]
      exact two_integerDistance_le_abs_sin ((H : ℝ) * u)
    have hsin_u_pos : 0 < |Real.sin (Real.pi * u)| := by
      have hl : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
        rw [← integerDistance_eq_abs_of_le_half hu_half]
        exact two_integerDistance_le_abs_sin u
      linarith
    have hsin_u_le : |Real.sin (Real.pi * u)| ≤ Real.pi * |u| := by
      calc |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
        _ = Real.pi * |u| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hnum : 4 * (H : ℝ) * |u| ≤ ‖∑ h ∈ range H, Ex ((h : ℝ) * u)‖ * (2 * (Real.pi * |u|)) := by
      have h1 : 4 * (H : ℝ) * |u| ≤ 2 * |Real.sin (Real.pi * ((H : ℝ) * u))| := by
        rw [abs_mul, abs_of_pos hHpos] at hsin_low
        linarith
      have h2 : ‖∑ h ∈ range H, Ex ((h : ℝ) * u)‖ * (2 * |Real.sin (Real.pi * u)|) ≤
          ‖∑ h ∈ range H, Ex ((h : ℝ) * u)‖ * (2 * (Real.pi * |u|)) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      linarith
    rw [div_le_iff₀ Real.pi_pos]
    have hpos2 : 0 < 2 * |u| := by positivity
    nlinarith

/-- Self-contained Discrete Gallagher Lemma: for every integer window `H ≥ 1`, the local
`L^2` integral of `expSum N b` on `[-1/(2H), 1/(2H)]` is bounded by `(π / (2H))^2` times
the discrete short-interval window variance of `b`. -/
theorem discrete_gallagher_integral_le (N H : ℕ) (hH : 1 ≤ H) (b : ℕ → ℂ) :
    (∫ u in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), ‖expSum N b u‖ ^ 2) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H b 0 := by
  classical
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set K : ℝ → ℂ := fun u => ∑ h ∈ range H, Ex ((h : ℝ) * u)
  set w : ℕ → ℂ := fun n =>
    ∑ m ∈ (range N).filter (fun m => m ≤ n ∧ n < m + H), b m
  have hprod : ∀ u : ℝ, K u * expSum N b u = ∑ n ∈ range (N + H), w n * Ex ((n : ℝ) * u) := by
    intro u
    rw [expSum_eq_Ex]
    dsimp only [K, w]
    rw [Finset.sum_mul_sum]
    have hinner : ∀ n ∈ range (N + H),
        (∑ m ∈ (range N).filter (fun m => m ≤ n ∧ n < m + H), b m) * Ex ((n : ℝ) * u) =
        ∑ m ∈ range N, if m ≤ n ∧ n < m + H then b m * Ex ((n : ℝ) * u) else 0 := by
      intro n _
      rw [sum_mul, sum_filter]
    rw [sum_congr rfl hinner]
    rw [Finset.sum_comm (s := range H), Finset.sum_comm (s := range (N + H))]
    refine sum_congr rfl fun m hm => ?_
    have hmN : m < N := mem_range.mp hm
    have hfib : (∑ n ∈ range (N + H),
        if m ≤ n ∧ n < m + H then b m * Ex ((n : ℝ) * u) else 0) =
        ∑ h ∈ range H, Ex ((h : ℝ) * u) * (b m * Ex ((m : ℝ) * u)) := by
      rw [← sum_filter]
      refine sum_bij' (fun n _ => n - m) (fun h _ => m + h) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨_, h1, h2⟩ := mem_filter.mp hn
        exact mem_range.mpr (by omega)
      · intro h hh
        have hhH : h < H := mem_range.mp hh
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
      · intro n hn
        have h1 := (mem_filter.mp hn).2.1
        omega
      · intro h _
        omega
      · intro n hn
        have h1 := (mem_filter.mp hn).2.1
        have hcast : ((n - m : ℕ) : ℝ) * u + (m : ℝ) * u = (n : ℝ) * u := by
          have : (n - m : ℕ) + m = n := Nat.sub_add_cancel h1
          have hR : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast this
          rw [← add_mul, hR]
        calc b m * Ex ((n : ℝ) * u) = b m * (Ex (((n - m : ℕ) : ℝ) * u) * Ex ((m : ℝ) * u)) := by
              rw [← Ex_add, hcast]
          _ = Ex (((n - m : ℕ) : ℝ) * u) * (b m * Ex ((m : ℝ) * u)) := by ring
    exact hfib.symm
  have hpars := parseval (range (N + H)) w (-1 / 2)
  have hrange_eq : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hrange_eq] at hpars
  have hfull : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖K u * expSum N b u‖ ^ 2) =
      shortIntervalVariance N H b 0 := by
    have hcongr : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖K u * expSum N b u‖ ^ 2) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖∑ n ∈ range (N + H), w n * Ex ((n : ℝ) * u)‖ ^ 2 :=
      intervalIntegral.integral_congr fun u _ => by rw [hprod u]
    rw [hcongr, hpars]
    unfold shortIntervalVariance
    refine sum_congr rfl fun n _ => ?_
    congr 2
    dsimp only [w]
    refine sum_congr rfl fun m _ => ?_
    have h0 : Ex 0 = 1 := by simpa using Ex_int 0
    simp [h0]
  have hcontK : Continuous K :=
    continuous_finsetSum _ fun h _ => continuous_Ex.comp (continuous_const.mul continuous_id)
  have hcontS : Continuous (fun u => expSum N b u) := by
    have heq : (fun u => expSum N b u) = fun u => ∑ m ∈ range N, b m * Ex ((m : ℝ) * u) :=
      funext fun u => expSum_eq_Ex N b u
    rw [heq]
    exact continuous_finsetSum _ fun m _ =>
      continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hcontKS : Continuous (fun u => ‖K u * expSum N b u‖ ^ 2) :=
    ((continuous_norm.comp (hcontK.mul hcontS)).pow 2)
  have hcontS2 : Continuous (fun u => ‖expSum N b u‖ ^ 2) :=
    (continuous_norm.comp hcontS).pow 2
  set r : ℝ := 1 / (2 * (H : ℝ))
  have hrpos : 0 < r := by positivity
  have hrle : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hsub : (∫ u in (-r)..r, ‖K u * expSum N b u‖ ^ 2) ≤
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖K u * expSum N b u‖ ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcontKS.intervalIntegrable (μ := volume) (-1 / 2) (-r))
      (hcontKS.intervalIntegrable (μ := volume) (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcontKS.intervalIntegrable (μ := volume) (-1 / 2) r)
      (hcontKS.intervalIntegrable (μ := volume) r (1 / 2))
    have hnn1 : 0 ≤ ∫ u in (-1 / 2 : ℝ)..(-r), ‖K u * expSum N b u‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ u in r..(1 / 2 : ℝ), ‖K u * expSum N b u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hrle fun _ _ => sq_nonneg _
    linarith
  have hlow : ((2 * (H : ℝ)) / Real.pi) ^ 2 * (∫ u in (-r)..r, ‖expSum N b u‖ ^ 2) ≤
      ∫ u in (-r)..r, ‖K u * expSum N b u‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul hcontS2).intervalIntegrable _ _)
      (hcontKS.intervalIntegrable _ _) fun u hu => ?_
    have habs : |u| ≤ r := abs_le.mpr hu
    have hK := norm_boxKernel_ge hH habs
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK 2) (sq_nonneg _)
  have hcomb : ((2 * (H : ℝ)) / Real.pi) ^ 2 * (∫ u in (-r)..r, ‖expSum N b u‖ ^ 2) ≤
      shortIntervalVariance N H b 0 := by linarith [hlow, hsub, hfull]
  have hpos_fac : 0 < ((2 * (H : ℝ)) / Real.pi) ^ 2 := by positivity
  have hinv : (Real.pi / (2 * (H : ℝ))) ^ 2 * ((2 * (H : ℝ)) / Real.pi) ^ 2 = 1 := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (Real.pi / (2 * (H : ℝ))) ^ 2 by positivity)
  calc
    (∫ u in (-r)..r, ‖expSum N b u‖ ^ 2)
        = (Real.pi / (2 * (H : ℝ))) ^ 2 * ((2 * (H : ℝ)) / Real.pi) ^ 2 *
            (∫ u in (-r)..r, ‖expSum N b u‖ ^ 2) := by rw [hinv, one_mul]
    _ = (Real.pi / (2 * (H : ℝ))) ^ 2 *
          (((2 * (H : ℝ)) / Real.pi) ^ 2 * (∫ u in (-r)..r, ‖expSum N b u‖ ^ 2)) := by ring
    _ ≤ (Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H b 0 := hmul

/-- Weighted derivative coefficient `m ↦ (2 * π * m * I) * c m` matching the derivative
of `expSum N c`. -/
noncomputable def derivWeight (c : ℕ → ℂ) (m : ℕ) : ℂ :=
  (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * c m

private lemma hasDerivAt_expSum_shift (N : ℕ) (c : ℕ → ℂ) (α₀ u : ℝ) :
    HasDerivAt (fun t => expSum N c (α₀ + t)) (expSum N (derivWeight c) (α₀ + u)) u := by
  have hfun : (fun t => expSum N c (α₀ + t)) =
      fun t => ∑ m ∈ range N, (c m * Ex ((m : ℝ) * α₀)) * Ex ((m : ℝ) * t) := by
    funext t
    rw [expSum_eq_Ex]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_add, Ex_add]
    ring
  have hderiv : expSum N (derivWeight c) (α₀ + u) =
      ∑ m ∈ range N, (c m * Ex ((m : ℝ) * α₀)) *
        (Ex ((m : ℝ) * u) * (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [expSum_eq_Ex]
    refine sum_congr rfl fun m _ => ?_
    unfold derivWeight
    rw [mul_add, Ex_add]
    ring
  rw [hfun, hderiv]
  exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_Ex (m : ℝ) u).const_mul _

private lemma continuous_expSum_shift (N : ℕ) (c : ℕ → ℂ) (α₀ : ℝ) :
    Continuous (fun u : ℝ => expSum N c (α₀ + u)) := by
  have heq : (fun u : ℝ => expSum N c (α₀ + u)) =
      fun u => ∑ m ∈ range N, (c m * Ex ((m : ℝ) * α₀)) * Ex ((m : ℝ) * u) := by
    funext u
    rw [expSum_eq_Ex]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_add, Ex_add]; ring
  rw [heq]
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))

private lemma integral_mul_norm_le_sqrt {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖f t‖ * ‖g t‖) ≤
      Real.sqrt ((∫ t in a..b, ‖f t‖ ^ 2) * (∫ t in a..b, ‖g t‖ ^ 2)) := by
  set I1 : ℝ := ∫ t in a..b, ‖f t‖ ^ 2
  set I2 : ℝ := ∫ t in a..b, ‖g t‖ ^ 2
  set J : ℝ := ∫ t in a..b, ‖f t‖ * ‖g t‖
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * I1 - 2 * lam * J + I2 := by
    intro lam
    have hnn : 0 ≤ ∫ t in a..b, (lam * ‖f t‖ - ‖g t‖) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : (fun t => (lam * ‖f t‖ - ‖g t‖) ^ 2) =
        fun t => lam ^ 2 * ‖f t‖ ^ 2 - 2 * lam * (‖f t‖ * ‖g t‖) + ‖g t‖ ^ 2 := by
      funext t; ring
    rw [hexp] at hnn
    have hc1 : Continuous (fun t => lam ^ 2 * ‖f t‖ ^ 2) :=
      continuous_const.mul ((continuous_norm.comp hf).pow 2)
    have hc2 : Continuous (fun t => 2 * lam * (‖f t‖ * ‖g t‖)) :=
      continuous_const.mul ((continuous_norm.comp hf).mul (continuous_norm.comp hg))
    have hc3 : Continuous (fun t => ‖g t‖ ^ 2) :=
      (continuous_norm.comp hg).pow 2
    have hadd := intervalIntegral.integral_add
      ((hc1.sub hc2).intervalIntegrable (μ := volume) a b)
      (hc3.intervalIntegrable (μ := volume) a b)
    have hsub := intervalIntegral.integral_sub
      (hc1.intervalIntegrable (μ := volume) a b)
      (hc2.intervalIntegrable (μ := volume) a b)
    have hm1 : (∫ t in a..b, lam ^ 2 * ‖f t‖ ^ 2) = lam ^ 2 * I1 :=
      intervalIntegral.integral_const_mul (lam ^ 2) (fun t => ‖f t‖ ^ 2)
    have hm2 : (∫ t in a..b, 2 * lam * (‖f t‖ * ‖g t‖)) = 2 * lam * J :=
      intervalIntegral.integral_const_mul (2 * lam) (fun t => ‖f t‖ * ‖g t‖)
    dsimp only [Pi.sub_apply] at hadd hsub
    linarith
  have hsq : J ^ 2 ≤ I1 * I2 := by
    by_cases hI1z : I1 = 0
    · have hzero : J = 0 := by
        by_contra hne
        have hpos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hne)
        have hbig := hquad ((I2 + 1) / (2 * J))
        rw [hI1z, mul_zero, zero_sub] at hbig
        have hcancel : 2 * ((I2 + 1) / (2 * J)) * J = I2 + 1 := by field_simp
        linarith
      rw [hzero, hI1z]; simp
    · have hI1p : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI1z)
      have hq := hquad (J / I1)
      have hmul := mul_nonneg hI1p.le hq
      have hsimp : I1 * ((J / I1) ^ 2 * I1 - 2 * (J / I1) * J + I2) = I1 * I2 - J ^ 2 := by
        field_simp; ring
      linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma shifted_gallagher_integral_le (N H : ℕ) (hH : 1 ≤ H) (g : ℕ → ℂ) (α₀ : ℝ) :
    (∫ t in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), ‖expSum N g (α₀ + t)‖ ^ 2) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H g α₀ := by
  have htwist : ∀ u : ℝ,
      expSum N g (α₀ + u) = expSum N (fun m => g m * Ex ((m : ℝ) * α₀)) u := by
    intro u
    rw [expSum_eq_Ex, expSum_eq_Ex]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_add, Ex_add]; ring
  have heq1 : (∫ t in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), ‖expSum N g (α₀ + t)‖ ^ 2) =
      ∫ t in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))),
        ‖expSum N (fun m => g m * Ex ((m : ℝ) * α₀)) t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ => by rw [htwist t]
  have heq2 : shortIntervalVariance N H (fun m => g m * Ex ((m : ℝ) * α₀)) 0 =
      shortIntervalVariance N H g α₀ := by
    unfold shortIntervalVariance
    refine sum_congr rfl fun n _ => ?_
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    refine sum_congr rfl fun m _ => ?_
    have h0 : Ex 0 = 1 := by simpa using Ex_int 0
    simp [h0]
  rw [heq1, ← heq2]
  exact discrete_gallagher_integral_le N H hH _

/-- Local Cluster-to-Short-Interval-Variance Transfer: for any arc center `α₀`, radius `Δ ≥ 0`,
and integer window `H ≥ 1` satisfying `Δ + 1 / (2 * N) ≤ 1 / (2 * H)`, the quadratic mean of
`expSum N c` over `arcBand N a α₀ Δ` is bounded directly by the twisted short-interval window
variances `shortIntervalVariance N H c α₀` and `shortIntervalVariance N H (derivWeight c) α₀`. -/
theorem arc_cluster_energy_le_short_interval_variance {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (a : ℕ → ℕ) (ha : reduced a) (c : ℕ → ℂ) (α₀ : ℝ) {Δ : ℝ} (_hΔ : 0 ≤ Δ)
    (hfit : Δ + 1 / (2 * (N : ℝ)) ≤ 1 / (2 * (H : ℝ))) :
    (∑ q ∈ arcBand N a α₀ Δ, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 *
        ((N : ℝ) * shortIntervalVariance N H c α₀ +
          Real.sqrt (shortIntervalVariance N H c α₀ *
            shortIntervalVariance N H (derivWeight c) α₀)) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set Q := arcBand N a α₀ Δ
  set δ : ℝ := 1 / (N : ℝ)
  set r : ℝ := 1 / (2 * (H : ℝ))
  have hδpos : 0 < δ := by positivity
  have hrpos : 0 < r := by positivity
  set f : ℝ → ℂ := fun u => expSum N c (α₀ + u)
  set f' : ℝ → ℂ := fun u => expSum N (derivWeight c) (α₀ + u)
  have hf_deriv : ∀ u, HasDerivAt f (f' u) u := fun u => hasDerivAt_expSum_shift N c α₀ u
  have hcont_f : Continuous f := continuous_expSum_shift N c α₀
  have hcont_f' : Continuous f' := continuous_expSum_shift N (derivWeight c) α₀
  set X : Finset ℝ := Q.image (arcOffset a α₀)
  have hinj : Set.InjOn (arcOffset a α₀) (Q : Set ℕ) :=
    (arcOffset_injOn hN a ha α₀).mono (fun q hq => Finset.mem_coe.mpr (mem_filter.mp hq).1)
  have hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → δ ≤ |u - v| := by
    intro u hu v hv huv
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp hu
    obtain ⟨q₂, hq₂, rfl⟩ := mem_image.mp hv
    exact arcOffset_sep (mem_filter.mp hq₁).1 (mem_filter.mp hq₂).1
      (fun h => huv (by rw [h])) a ha α₀
  have hbd : ∀ u ∈ X, (-r) + δ / 2 ≤ u ∧ u ≤ r - δ / 2 := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    have hle : |arcOffset a α₀ q| ≤ Δ := (mem_filter.mp hq).2
    have habs := abs_le.mp hle
    have hhalf : δ / 2 = 1 / (2 * (N : ℝ)) := by dsimp [δ]; ring
    constructor <;> linarith
  have hq_val : ∀ q ∈ Q, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2 = ‖f (arcOffset a α₀ q)‖ ^ 2 := by
    intro q _
    have hshift : α₀ + arcOffset a α₀ q = (a q : ℝ) / q + (-(round ((a q : ℝ) / q - α₀)) : ℤ) := by
      unfold arcOffset; push_cast; ring
    dsimp only [f]
    rw [hshift, expSum_periodic_int]
  have hmid : ∀ u ∈ X,
      ‖f u‖ ^ 2 ≤ (N : ℝ) * (∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ ^ 2) +
        ∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ * ‖f' t‖ := by
    intro u _
    have hm := gallagher_midpoint hf_deriv hcont_f' u (δ / 2) (by positivity)
    have hfac : 1 / (2 * (δ / 2)) = (N : ℝ) := by dsimp [δ]; field_simp
    rwa [hfac] at hm
  have hw1 := sum_windows_le (fun t => ‖f t‖ ^ 2) ((continuous_norm.comp hcont_f).pow 2)
    (fun _ => sq_nonneg _) δ hδpos X (-r) r hsep hbd (by linarith)
  have hw2 := sum_windows_le (fun t => ‖f t‖ * ‖f' t‖)
    ((continuous_norm.comp hcont_f).mul (continuous_norm.comp hcont_f'))
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) δ hδpos X (-r) r hsep hbd (by linarith)
  have hI1_le : (∫ t in (-r)..r, ‖f t‖ ^ 2) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H c α₀ :=
    shifted_gallagher_integral_le N H hH c α₀
  have hI2_le : (∫ t in (-r)..r, ‖f' t‖ ^ 2) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H (derivWeight c) α₀ :=
    shifted_gallagher_integral_le N H hH (derivWeight c) α₀
  have hI2_nn : 0 ≤ ∫ t in (-r)..r, ‖f' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hcs := integral_mul_norm_le_sqrt hcont_f hcont_f' (show -r ≤ r by linarith)
  have hsqrt_le : Real.sqrt ((∫ t in (-r)..r, ‖f t‖ ^ 2) * (∫ t in (-r)..r, ‖f' t‖ ^ 2)) ≤
      (Real.pi / (2 * (H : ℝ))) ^ 2 *
        Real.sqrt (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀) := by
    have hfac_nn : 0 ≤ (Real.pi / (2 * (H : ℝ))) ^ 2 := sq_nonneg _
    have hmul : (∫ t in (-r)..r, ‖f t‖ ^ 2) * (∫ t in (-r)..r, ‖f' t‖ ^ 2) ≤
        ((Real.pi / (2 * (H : ℝ))) ^ 2) ^ 2 *
          (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀) := by
      calc (∫ t in (-r)..r, ‖f t‖ ^ 2) * (∫ t in (-r)..r, ‖f' t‖ ^ 2)
          ≤ ((Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H c α₀) *
              ((Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H (derivWeight c) α₀) :=
            mul_le_mul hI1_le hI2_le hI2_nn
              (mul_nonneg hfac_nn (sum_nonneg fun _ _ => sq_nonneg _))
        _ = ((Real.pi / (2 * (H : ℝ))) ^ 2) ^ 2 *
              (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀) := by ring
    calc Real.sqrt ((∫ t in (-r)..r, ‖f t‖ ^ 2) * (∫ t in (-r)..r, ‖f' t‖ ^ 2))
        ≤ Real.sqrt (((Real.pi / (2 * (H : ℝ))) ^ 2) ^ 2 *
            (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (((Real.pi / (2 * (H : ℝ))) ^ 2) ^ 2) *
            Real.sqrt (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (Real.pi / (2 * (H : ℝ))) ^ 2 *
            Real.sqrt (shortIntervalVariance N H c α₀ * shortIntervalVariance N H (derivWeight c) α₀) := by
          rw [Real.sqrt_sq hfac_nn]
  calc
    (∑ q ∈ Q, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2)
        = ∑ q ∈ Q, ‖f (arcOffset a α₀ q)‖ ^ 2 := sum_congr rfl hq_val
    _ = ∑ u ∈ X, ‖f u‖ ^ 2 := sum_image_of_inj (arcOffset a α₀) (fun u => ‖f u‖ ^ 2) Q hinj
    _ ≤ ∑ u ∈ X, ((N : ℝ) * (∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ ^ 2) +
          ∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ * ‖f' t‖) := sum_le_sum hmid
    _ = (N : ℝ) * (∑ u ∈ X, ∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ ^ 2) +
          ∑ u ∈ X, ∫ t in (u - δ / 2)..(u + δ / 2), ‖f t‖ * ‖f' t‖ := by
          rw [sum_add_distrib, ← mul_sum]
    _ ≤ (N : ℝ) * (∫ t in (-r)..r, ‖f t‖ ^ 2) + ∫ t in (-r)..r, ‖f t‖ * ‖f' t‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hw1 hNpos.le) hw2
    _ ≤ (N : ℝ) * ((Real.pi / (2 * (H : ℝ))) ^ 2 * shortIntervalVariance N H c α₀) +
          (Real.pi / (2 * (H : ℝ))) ^ 2 *
            Real.sqrt (shortIntervalVariance N H c α₀ *
              shortIntervalVariance N H (derivWeight c) α₀) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hI1_le hNpos.le) (hcs.trans hsqrt_le)
    _ = (Real.pi / (2 * (H : ℝ))) ^ 2 *
          ((N : ℝ) * shortIntervalVariance N H c α₀ +
            Real.sqrt (shortIntervalVariance N H c α₀ *
              shortIntervalVariance N H (derivWeight c) α₀)) := by ring

/-- Ramanujan major-arc main term centered at `b / r`:
`(μ(r) / φ(r)) * ∑_{m < N} Ex (m * (x - b / r))`. -/
noncomputable def ramanujanMainTerm (N r : ℕ) (b : ℤ) (x : ℝ) : ℂ :=
  (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ)) : ℂ) *
    ∑ m ∈ range N, Ex ((m : ℝ) * (x - (b : ℝ) / r))

/-- Unconditional quadratic-mean bound on the Ramanujan major-arc main term around any
small-denominator rational `b / r` (`0 < r` and `2 * r < sqrt N`): the main term contributes
at most `(r / φ(r))^2 * N^(3/2) / 4`, saving `N^(5/12)` below `N^(23/12)` for bounded `r`. -/
theorem ramanujan_main_term_band_energy_le {N r : ℕ} (hN : 1 ≤ N) (hrpos : 0 < r)
    (hr_small : 2 * r < N.sqrt) (b : ℤ) (a : ℕ → ℕ) (ha : reduced a) :
    (∑ q ∈ band N, ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2) ≤
      ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hphi_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.2 hrpos
  have hrposR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hpt : ∀ q ∈ band N,
      ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2 ≤
        ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) / 4 := by
    intro q hq
    have h4 : N ≤ 4 * q ^ 2 := (mem_filter.mp hq).2.2
    have hrq : r < q := by
      by_contra! hqr
      have hsq : N.sqrt ^ 2 ≤ N := Nat.sqrt_le' N
      have h1 : (2 * r + 1) ^ 2 ≤ N.sqrt ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 4 * q ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      nlinarith
    have hgap := (band_rational_cluster_gap hq hrpos hrq b a ha).1.trans
      (band_rational_cluster_gap hq hrpos hrq b a ha).2
    set θ : ℝ := (a q : ℝ) / q - (b : ℝ) / r
    have hdist_pos : 0 < integerDistance θ := lt_of_lt_of_le (by positivity) hgap
    have hsum_eq : (∑ m ∈ range N, Ex ((m : ℝ) * θ)) =
        ∑ m ∈ range N, OAI.Problem337.RealPhase.phase ((m : ℝ) * θ) := by
      refine sum_congr rfl fun m _ => ?_
      unfold Ex OAI.Problem337.RealPhase.phase
      congr 1; push_cast; ring
    have hgeom : ‖∑ m ∈ range N, Ex ((m : ℝ) * θ)‖ ≤ (r : ℝ) * Real.sqrt N / 2 := by
      rw [hsum_eq]
      have henv := OAI.Problem337.RealPhase.norm_sum_phase_le_envelope θ N
      unfold OAI.Problem337.RealPhase.envelope at henv
      rw [ite_eq_right hdist_pos.ne'] at henv
      calc
        _ ≤ 1 / (2 * integerDistance θ) := henv.trans (min_le_right _ _)
        _ ≤ 1 / (2 * (1 / ((r : ℝ) * Real.sqrt N))) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (r : ℝ) * Real.sqrt N / 2 := by field_simp
    have hmoe : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    have hnorm : ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ≤
        ((r : ℝ) / (r.totient : ℝ)) * (Real.sqrt N / 2) := by
      unfold ramanujanMainTerm
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hphi_pos]
      calc
        _ ≤ (1 / (r.totient : ℝ)) * ((r : ℝ) * Real.sqrt N / 2) :=
              mul_le_mul (div_le_div_of_nonneg_right hmoe hphi_pos.le) hgeom
                (norm_nonneg _) (by positivity)
        _ = ((r : ℝ) / (r.totient : ℝ)) * (Real.sqrt N / 2) := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc
      _ ≤ (((r : ℝ) / (r.totient : ℝ)) * (Real.sqrt N / 2)) ^ 2 := hsq
      _ = ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (Real.sqrt N ^ 2 / 4) := by ring
      _ = ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) / 4 := by
            rw [Real.sq_sqrt hNpos.le]; ring
  have hpow : Real.sqrt N * (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  calc
    (∑ q ∈ band N, ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ _q ∈ band N, (((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) / 4) := sum_le_sum hpt
    _ = ((band N).card : ℝ) * (((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) / 4) := by simp
    _ ≤ Real.sqrt N * (((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (by positivity)
    _ = ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (Real.sqrt N * (N : ℝ)) / 4 := by ring
    _ = ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) / 4 := by rw [hpow]

/-- Centered von Mangoldt weights `Λ(m) - 1`, removing the constant main term at `α₀ = 0`. -/
noncomputable def centeredMangoldt (m : ℕ) : ℂ := mangoldt m - 1

/-- Exact transfer for the constant numerator `a q = 1`: for `N ≥ 64` and window
`H = ⌊sqrt N / 6⌋₊`, the quadratic mean `∑_{q ∈ band N} ‖S(N, 1/q)‖^2` is bounded by
`N^(3/2) / 2` plus the centered short-interval prime variance at scale `H ≍ sqrt N`. -/
theorem one_over_q_reduced_to_short_interval_variance {N : ℕ} (hN : 64 ≤ N) :
    let H : ℕ := ⌊Real.sqrt N / 6⌋₊
    (∑ q ∈ band N, ‖mangoldtSum N ((1 : ℝ) / q)‖ ^ 2) ≤
      (N : ℝ) ^ (3 / 2 : ℝ) / 2 +
        2 * (Real.pi / (2 * (H : ℝ))) ^ 2 *
          ((N : ℝ) * shortIntervalVariance N H centeredMangoldt 0 +
            Real.sqrt (shortIntervalVariance N H centeredMangoldt 0 *
              shortIntervalVariance N H (derivWeight centeredMangoldt) 0)) := by
  intro H
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsqrt_ge : (8 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hNpos.le]
    have : (64 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hHpos : 1 ≤ H := by
    apply Nat.le_floor
    linarith
  have hHle : (H : ℝ) ≤ Real.sqrt N / 6 := Nat.floor_le (by positivity)
  have hred : reduced (fun _ => 1) := fun q hq => ⟨hq.one_lt, Nat.coprime_one_left q⟩
  have hsqrtN_gt2 : 2 * 1 < N.sqrt := by
    have : 8 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have hmain := ramanujan_main_term_band_energy_le (show 1 ≤ N by omega) (by decide : 0 < 1)
    hsqrtN_gt2 0 (fun _ => 1) hred
  have hmain_eq : ∀ q ∈ band N,
      ramanujanMainTerm N 1 0 ((1 : ℝ) / q) = expSum N (fun _ => (1 : ℂ)) ((1 : ℝ) / q) := by
    intro q _
    unfold ramanujanMainTerm
    rw [expSum_eq_Ex]
    simp
  have hsplit : ∀ q ∈ band N,
      ‖mangoldtSum N ((1 : ℝ) / q)‖ ^ 2 ≤
        2 * ‖ramanujanMainTerm N 1 0 ((1 : ℝ) / q)‖ ^ 2 +
        2 * ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖ ^ 2 := by
    intro q hq
    have heq : mangoldtSum N ((1 : ℝ) / q) =
        ramanujanMainTerm N 1 0 ((1 : ℝ) / q) + expSum N centeredMangoldt ((1 : ℝ) / q) := by
      rw [hmain_eq q hq]
      unfold mangoldtSum expSum centeredMangoldt
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      ring
    rw [heq]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (ramanujanMainTerm N 1 0 ((1 : ℝ) / q))
        (expSum N centeredMangoldt ((1 : ℝ) / q))) 2
    nlinarith [sq_nonneg (‖ramanujanMainTerm N 1 0 ((1 : ℝ) / q)‖ -
      ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖)]
  set Δ : ℝ := 2 / Real.sqrt N
  have hband_sub : band N ⊆ arcBand N (fun _ => 1) 0 Δ := by
    intro q hq
    refine mem_filter.mpr ⟨hq, ?_⟩
    obtain ⟨hp, _, _, hdiv⟩ := band_mem_bounds (show 2 ≤ N by omega) hq
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hp.pos
    have h1q : (1 : ℝ) / q ≤ Δ := by
      dsimp [Δ]
      rw [div_le_div_iff₀ hqpos (Real.sqrt_pos.2 hNpos)]
      have h4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
      have hmin : Real.sqrt N ≤ 2 * (q : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    have hle := integerDistance_le_abs_sub_int (((1 : ℕ) : ℝ) / q - 0) 0
    simp only [Nat.cast_one, sub_zero, Int.cast_zero, abs_of_pos (one_div_pos.mpr hqpos)] at hle
    simpa only [Nat.cast_one, sub_zero] using hle.trans h1q
  have hfit : Δ + 1 / (2 * (N : ℝ)) ≤ 1 / (2 * (H : ℝ)) := by
    have hHposR : (0 : ℝ) < H := by exact_mod_cast hHpos
    have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / Real.sqrt N := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hNpos)]
      nlinarith [Real.sq_sqrt hNpos.le]
    have h4 : Δ + 1 / (2 * (N : ℝ)) ≤ 3 / Real.sqrt N := by
      dsimp [Δ]
      calc 2 / Real.sqrt N + 1 / (2 * (N : ℝ)) ≤ 2 / Real.sqrt N + 1 / Real.sqrt N := by linarith
        _ = 3 / Real.sqrt N := by ring
    have h5 : 3 / Real.sqrt N ≤ 1 / (2 * (H : ℝ)) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hNpos) (by positivity)]
      linarith
    exact h4.trans h5
  have hcl := arc_cluster_energy_le_short_interval_variance (show 1 ≤ N by omega) hHpos
    (fun _ => 1) hred centeredMangoldt 0 (by positivity) hfit
  have hcenter : (∑ q ∈ band N, ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖ ^ 2) ≤
      ∑ q ∈ arcBand N (fun _ => 1) 0 Δ, ‖expSum N centeredMangoldt (((1 : ℕ) : ℝ) / q)‖ ^ 2 := by
    simpa only [Nat.cast_one] using
      sum_le_sum_of_subset_of_nonneg hband_sub (fun _ _ _ => sq_nonneg _)
  have hmain' : (∑ q ∈ band N, ‖ramanujanMainTerm N 1 0 ((1 : ℝ) / q)‖ ^ 2) ≤
      (N : ℝ) ^ (3 / 2 : ℝ) / 4 := by
    simpa using hmain
  calc
    (∑ q ∈ band N, ‖mangoldtSum N ((1 : ℝ) / q)‖ ^ 2)
        ≤ ∑ q ∈ band N, (2 * ‖ramanujanMainTerm N 1 0 ((1 : ℝ) / q)‖ ^ 2 +
            2 * ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖ ^ 2) := sum_le_sum hsplit
    _ = 2 * (∑ q ∈ band N, ‖ramanujanMainTerm N 1 0 ((1 : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ band N, ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * ((N : ℝ) ^ (3 / 2 : ℝ) / 4) +
          2 * ((Real.pi / (2 * (H : ℝ))) ^ 2 *
            ((N : ℝ) * shortIntervalVariance N H centeredMangoldt 0 +
              Real.sqrt (shortIntervalVariance N H centeredMangoldt 0 *
                shortIntervalVariance N H (derivWeight centeredMangoldt) 0))) := by
          have h2 : (∑ q ∈ band N, ‖expSum N centeredMangoldt ((1 : ℝ) / q)‖ ^ 2) ≤ _ :=
            hcenter.trans hcl
          linarith
    _ = _ := by ring

/-- Self-contained Dirichlet approximation theorem via the pigeonhole principle:
for any `α ∈ ℝ` and integer `Q₀ ≥ 1`, there exist `1 ≤ r ≤ Q₀` and `b ∈ ℤ` with
`Nat.Coprime b.natAbs r` and `|α - b / r| ≤ 1 / (r * Q₀)`. -/
theorem dirichlet_approx (α : ℝ) {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) :
    ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ r ≤ Q₀ ∧ Nat.Coprime b.natAbs r ∧
      |α - (b : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (Q₀ : ℝ)) := by
  have hQpos : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀
  let f : ℕ → ℕ := fun j => ⌊(Q₀ : ℝ) * Int.fract ((j : ℝ) * α)⌋₊
  have hmaps : Set.MapsTo f (range (Q₀ + 1) : Set ℕ) (range Q₀ : Set ℕ) := by
    intro j _
    simp only [Finset.mem_coe, mem_range]
    have hlt : (Q₀ : ℝ) * Int.fract ((j : ℝ) * α) < (Q₀ : ℝ) := by
      have hf := Int.fract_lt_one ((j : ℝ) * α)
      nlinarith
    exact (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).mpr hlt
  have hcard : (range Q₀).card < (range (Q₀ + 1)).card := by simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hj₁' : j₁ ≤ Q₀ := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
  have hj₂' : j₂ ≤ Q₀ := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
  suffices hraw : ∃ (r' : ℕ) (b' : ℤ), 1 ≤ r' ∧ r' ≤ Q₀ ∧
      |(r' : ℝ) * α - (b' : ℝ)| ≤ 1 / (Q₀ : ℝ) by
    obtain ⟨r', b', hr'1, hr'Q, hbd⟩ := hraw
    set g : ℕ := Nat.gcd b'.natAbs r'
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hgr : g ∣ r' := Nat.gcd_dvd_right _ _
    have hgbN : g ∣ b'.natAbs := Nat.gcd_dvd_left _ _
    have hgbZ : (g : ℤ) ∣ b' := Int.natCast_dvd.mpr hgbN
    set r : ℕ := r' / g
    set b : ℤ := b' / (g : ℤ)
    have hr_mul : r * g = r' := Nat.div_mul_cancel hgr
    have hb_mul : b * (g : ℤ) = b' := Int.ediv_mul_cancel hgbZ
    have hr1 : 1 ≤ r := by
      by_contra! h0
      have hr0 : r = 0 := Nat.lt_one_iff.mp h0
      rw [hr0, zero_mul] at hr_mul
      exact (show r' ≠ 0 by omega) hr_mul.symm
    have hrQ : r ≤ Q₀ := (Nat.div_le_self r' g).trans hr'Q
    have hcop : Nat.Coprime b.natAbs r := by
      have habs : b.natAbs = b'.natAbs / g := by
        have h1 : b.natAbs * g = b'.natAbs := by
          have := congrArg Int.natAbs hb_mul
          simpa [Int.natAbs_mul] using this
        exact Nat.eq_div_of_mul_eq_left hgpos.ne' h1
      rw [habs]
      exact Nat.coprime_div_gcd_div_gcd hgpos
    refine ⟨r, b, hr1, hrQ, hcop, ?_⟩
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hgposR : (0 : ℝ) < g := by exact_mod_cast hgpos
    have hcast_r : (r' : ℝ) = (r : ℝ) * (g : ℝ) := by exact_mod_cast hr_mul.symm
    have hcast_b : (b' : ℝ) = (b : ℝ) * (g : ℝ) := by exact_mod_cast hb_mul.symm
    have h1 : |(r : ℝ) * α - (b : ℝ)| ≤ 1 / ((g : ℝ) * (Q₀ : ℝ)) := by
      rw [hcast_r, hcast_b] at hbd
      have hfac : (r : ℝ) * (g : ℝ) * α - (b : ℝ) * (g : ℝ) =
          (g : ℝ) * ((r : ℝ) * α - (b : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_pos hgposR] at hbd
      rw [le_div_iff₀ (mul_pos hgposR hQpos)]
      have := (le_div_iff₀ hQpos).mp hbd
      linarith
    have h2 : 1 / ((g : ℝ) * (Q₀ : ℝ)) ≤ 1 / (Q₀ : ℝ) := by
      refine one_div_le_one_div_of_le hQpos ?_
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
      nlinarith
    have h3 : |(r : ℝ) * α - (b : ℝ)| ≤ 1 / (Q₀ : ℝ) := h1.trans h2
    have hrew : α - (b : ℝ) / (r : ℝ) = ((r : ℝ) * α - (b : ℝ)) / (r : ℝ) := by field_simp
    rw [hrew, abs_div, abs_of_pos hrpos]
    calc
      |(r : ℝ) * α - (b : ℝ)| / (r : ℝ) ≤ (1 / (Q₀ : ℝ)) / (r : ℝ) :=
        div_le_div_of_nonneg_right h3 hrpos.le
      _ = 1 / ((r : ℝ) * (Q₀ : ℝ)) := by field_simp
  have hstep : ∀ {u v : ℕ}, u < v → v ≤ Q₀ → f u = f v →
      ∃ (r' : ℕ) (b' : ℤ), 1 ≤ r' ∧ r' ≤ Q₀ ∧ |(r' : ℝ) * α - (b' : ℝ)| ≤ 1 / (Q₀ : ℝ) := by
    intro u v huv hvQ hfe
    refine ⟨v - u, ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋, by omega, by omega, ?_⟩
    have hsub : ((v - u : ℕ) : ℝ) * α - ((⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋ : ℤ) : ℝ) =
        Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
      have hv_eq : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub huv.le
      rw [hv_eq]
      simp only [Int.fract, Int.cast_sub]
      ring
    rw [hsub]
    have hfu1 : (f u : ℝ) ≤ (Q₀ : ℝ) * Int.fract ((u : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hfu2 : (Q₀ : ℝ) * Int.fract ((u : ℝ) * α) < (f u : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfv1 : (f v : ℝ) ≤ (Q₀ : ℝ) * Int.fract ((v : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hfv2 : (Q₀ : ℝ) * Int.fract ((v : ℝ) * α) < (f v : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfe] at hfu1 hfu2
    have hdiff : |(Q₀ : ℝ) * (Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α))| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hQpos] at hdiff
    exact (le_div_iff₀ hQpos).mpr (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep hlt hj₂' hfeq
  · exact hstep hgt hj₁' hfeq.symm

/-- Major-arc cluster band: moduli `q ∈ band N` whose reduced fraction `a q / q` admits a
small-denominator rational approximation `|a q / q - b / r| ≤ 1 / (r * Q₀)` with `1 ≤ r ≤ R`. -/
noncomputable def majorClusterBand (N : ℕ) (a : ℕ → ℕ) (R Q₀ : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q =>
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∃ b : ℤ, Nat.Coprime b.natAbs r ∧
      |(a q : ℝ) / q - (b : ℝ) / r| ≤ 1 / ((r : ℝ) * (Q₀ : ℝ)))

/-- Complementary minor-arc band: moduli in `band N` avoiding all `(R, Q₀)`-major clusters. -/
noncomputable def minorArcBand (N : ℕ) (a : ℕ → ℕ) (R Q₀ : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q =>
    ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∃ b : ℤ, Nat.Coprime b.natAbs r ∧
      |(a q : ℝ) / q - (b : ℝ) / r| ≤ 1 / ((r : ℝ) * (Q₀ : ℝ)))

/-- Every modulus in `minorArcBand N a R Q₀` admits a reduced Dirichlet approximation
`b / r` with genuinely intermediate denominator `R < r ≤ Q₀`. -/
theorem minorArcBand_intermediate_approx {N R Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    (a : ℕ → ℕ) {q : ℕ} (hq : q ∈ minorArcBand N a R Q₀) :
    ∃ (r : ℕ) (b : ℤ), R < r ∧ r ≤ Q₀ ∧ Nat.Coprime b.natAbs r ∧
      |(a q : ℝ) / q - (b : ℝ) / r| ≤ 1 / ((r : ℝ) * (Q₀ : ℝ)) := by
  classical
  have hnot : ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∃ b : ℤ, Nat.Coprime b.natAbs r ∧
      |(a q : ℝ) / q - (b : ℝ) / r| ≤ 1 / ((r : ℝ) * (Q₀ : ℝ)) := by
    unfold minorArcBand at hq
    exact (mem_filter.mp hq).2
  obtain ⟨r, b, hr1, hrQ, hcop, hbd⟩ := dirichlet_approx ((a q : ℝ) / q) hQ₀
  have hgt : R < r := by
    by_contra! hle
    exact hnot ⟨r, hr1, hle, b, hcop, hbd⟩
  exact ⟨r, b, hgt, hrQ, hcop, hbd⟩

/-- Exact lossless partition of the band energy into `(R, Q₀)`-major clusters and
intermediate-denominator minor-arc moduli. -/
theorem band_energy_major_minor_split (N R Q₀ : ℕ) (a : ℕ → ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ band N, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) =
      (∑ q ∈ majorClusterBand N a R Q₀, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) +
      (∑ q ∈ minorArcBand N a R Q₀, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) := by
  classical
  unfold majorClusterBand minorArcBand
  exact (sum_filter_add_sum_filter_not (band N) _ _).symm

/-- Every single rational cluster `(b / r, 1 / (r * Q₀))` in the major-arc band with `r ≤ R`
and `2 * r < sqrt N` reduces directly to the centered short-interval variance modulo `r`
after subtracting the Ramanujan main term. -/
theorem major_cluster_reduced_to_centered_variance {N r Q₀ H : ℕ} (hN : 1 ≤ N)
    (hrpos : 0 < r) (hr_small : 2 * r < N.sqrt) (hH : 1 ≤ H)
    (hfit : 1 / ((r : ℝ) * (Q₀ : ℝ)) + 1 / (2 * (N : ℝ)) ≤ 1 / (2 * (H : ℝ)))
    (b : ℤ) (a : ℕ → ℕ) (ha : reduced a) :
    let w : ℕ → ℂ := fun m => mangoldt m -
      (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ)) : ℂ) *
        Ex (-((m : ℝ) * ((b : ℝ) / r)))
    (∑ q ∈ arcBand N a ((b : ℝ) / r) (1 / ((r : ℝ) * (Q₀ : ℝ))),
      ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
      ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) / 2 +
        2 * (Real.pi / (2 * (H : ℝ))) ^ 2 *
          ((N : ℝ) * shortIntervalVariance N H w ((b : ℝ) / r) +
            Real.sqrt (shortIntervalVariance N H w ((b : ℝ) / r) *
              shortIntervalVariance N H (derivWeight w) ((b : ℝ) / r))) := by
  intro w
  set Δ : ℝ := 1 / ((r : ℝ) * (Q₀ : ℝ))
  have hΔ : 0 ≤ Δ := by positivity
  have hmain_sub : (∑ q ∈ arcBand N a ((b : ℝ) / r) Δ,
      ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2) ≤
      ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) / 4 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (ramanujan_main_term_band_energy_le hN hrpos hr_small b a ha)
  have hsplit : ∀ q ∈ arcBand N a ((b : ℝ) / r) Δ,
      ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤
        2 * ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2 +
        2 * ‖expSum N w ((a q : ℝ) / q)‖ ^ 2 := by
    intro q _
    have heq : mangoldtSum N ((a q : ℝ) / q) =
        ramanujanMainTerm N r b ((a q : ℝ) / q) + expSum N w ((a q : ℝ) / q) := by
      unfold mangoldtSum ramanujanMainTerm
      rw [expSum_eq_Ex, expSum_eq_Ex, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      dsimp only [w]
      have hphase : Ex ((m : ℝ) * ((a q : ℝ) / q - (b : ℝ) / r)) =
          Ex (-((m : ℝ) * ((b : ℝ) / r))) * Ex ((m : ℝ) * ((a q : ℝ) / q)) := by
        rw [← Ex_add]; congr 1; ring
      rw [hphase]
      ring
    rw [heq]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (ramanujanMainTerm N r b ((a q : ℝ) / q))
        (expSum N w ((a q : ℝ) / q))) 2
    nlinarith [sq_nonneg (‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ -
      ‖expSum N w ((a q : ℝ) / q)‖)]
  have hcl := arc_cluster_energy_le_short_interval_variance hN hH a ha w ((b : ℝ) / r) hΔ hfit
  calc
    (∑ q ∈ arcBand N a ((b : ℝ) / r) Δ, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ q ∈ arcBand N a ((b : ℝ) / r) Δ,
            (2 * ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖expSum N w ((a q : ℝ) / q)‖ ^ 2) := sum_le_sum hsplit
    _ = 2 * (∑ q ∈ arcBand N a ((b : ℝ) / r) Δ,
            ‖ramanujanMainTerm N r b ((a q : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ arcBand N a ((b : ℝ) / r) Δ,
            ‖expSum N w ((a q : ℝ) / q)‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by linarith

/-! ## Section 2: Direction B — Phase-Preserving Character Expansion, Parseval Barrier, and L1 Duality -/

noncomputable local instance (q : ℕ) : Fintype (ZMod q)ˣ := unitFintype q

/-- All nonprincipal complex Dirichlet characters modulo `q`. -/
noncomputable def nonprincipalChars (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ => χ ≠ 1)

private lemma mem_nonprincipalChars {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalChars q ↔ χ ≠ 1 := by
  classical
  simp [nonprincipalChars]

private lemma prime_isPrimitive_of_ne_one {q : ℕ} (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rcases (Nat.dvd_prime hq).1 χ.conductor_dvd_level with h | h
  · exact (hχ (χ.eq_one_iff_conductor_eq_one.2 h)).elim
  · exact h

private lemma nonprincipalChars_eq_primChars {q : ℕ} (hq : q.Prime) :
    nonprincipalChars q = primChars q := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  ext χ
  simp only [mem_nonprincipalChars, primChars, mem_filter, mem_univ, true_and]
  constructor
  · exact prime_isPrimitive_of_ne_one hq
  · intro hprim h1
    subst h1
    have hc : (1 : DirichletCharacter ℂ q).conductor = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
    have hq1 : q = 1 := hprim.symm.trans hc
    exact hq.ne_one hq1

/-- Principal-character (divisibility + average) coefficient of `expSum N c (b / q)` at prime `q`. -/
noncomputable def principalCoeff (N q : ℕ) (c : ℕ → ℂ) : ℂ :=
  (∑ m ∈ (range N).filter (fun m => q ∣ m), c m) -
    (∑ m ∈ (range N).filter (fun m => ¬ q ∣ m), c m) / (q.totient : ℂ)

/-- Phase-preserving nonprincipal Gauss-sum character expansion of `expSum N c (b / q)`:
retains the exact Gauss-sum phases `gaussSum χ⁻¹ stdAddChar * χ(b)` inside the `χ`-sum. -/
noncomputable def phasePreservingCharSum (N q b : ℕ) (c : ℕ → ℂ) : ℂ :=
  if h : q = 0 then 0
  else
    letI : NeZero q := ⟨h⟩
    (∑ χ ∈ nonprincipalChars q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * charSum c 0 N q χ) / (q.totient : ℂ)

private lemma phasePreservingCharSum_of_ne_zero (N q b : ℕ) [NeZero q] (c : ℕ → ℂ) :
    phasePreservingCharSum N q b c =
      (∑ χ ∈ nonprincipalChars q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * charSum c 0 N q χ) / (q.totient : ℂ) := by
  unfold phasePreservingCharSum
  rw [dite_eq_right (NeZero.ne q)]

private lemma sum_units_stdAddChar_eq_neg_one {q : ℕ} (hq : q.Prime) {m : ℕ} (hm : ¬ q ∣ m) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) = -1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hm_cop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm_cop
  have h1 : (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) =
      ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar ((m : ZMod q) * x) := by
    rw [← sum_units_eq_sum_residues (1 : DirichletCharacter ℂ q)]
    refine sum_congr rfl fun u _ => ?_
    rw [MulChar.one_apply u.isUnit, one_mul]
  have h2 : (∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar ((m : ZMod q) * x)) =
      (∑ x : ZMod q, ZMod.stdAddChar ((m : ZMod q) * x)) - 1 := by
    have hsplit : (∑ x : ZMod q, ZMod.stdAddChar ((m : ZMod q) * x)) =
        ZMod.stdAddChar ((m : ZMod q) * 0) +
          ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, ZMod.stdAddChar ((m : ZMod q) * x) :=
      (add_sum_erase Finset.univ _ (mem_univ (0 : ZMod q))).symm
    have h0 : ZMod.stdAddChar ((m : ZMod q) * 0) = 1 := by simp
    have hmul_zero : (1 : DirichletCharacter ℂ q) (0 : ZMod q) *
        ZMod.stdAddChar ((m : ZMod q) * 0) = 0 := by
      have hnu : ¬ IsUnit (0 : ZMod q) := by
        rw [isUnit_zero_iff]
        exact zero_ne_one
      rw [MulChar.map_nonunit _ hnu, zero_mul]
    have h1_split : (∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x *
          ZMod.stdAddChar ((m : ZMod q) * x)) =
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, ZMod.stdAddChar ((m : ZMod q) * x) := by
      rw [← add_sum_erase Finset.univ _ (mem_univ (0 : ZMod q)), hmul_zero, zero_add]
      refine sum_congr rfl fun x hx => ?_
      have hxne : x ≠ 0 := (mem_erase.mp hx).1
      have hxu : IsUnit x := isUnit_iff_ne_zero.mpr hxne
      rw [MulChar.one_apply hxu, one_mul]
    rw [h1_split, hsplit, h0]
    ring
  have hzero : (∑ x : ZMod q, ZMod.stdAddChar ((m : ZMod q) * x)) = 0 := by
    have hbij : (∑ x : ZMod q, ZMod.stdAddChar ((m : ZMod q) * x)) =
        ∑ y : ZMod q, ZMod.stdAddChar y :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (m : ZMod q) hm_unit.ne_zero) _ _ fun _ => rfl
    rw [hbij]
    have hne1 : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 1 := by
      intro heq
      have h1val : ZMod.stdAddChar (1 : ZMod q) = 1 := by
        have := congrArg (fun f : AddChar (ZMod q) ℂ => f (1 : ZMod q)) heq
        simpa using this
      have hex : ZMod.stdAddChar (1 : ZMod q) = Ex (1 / (q : ℝ)) := by
        have := stdAddChar_mul_eq_Ex q 1 1
        simpa using this
      rw [hex] at h1val
      have hsub : ‖Ex (1 / (q : ℝ)) - 1‖ = 0 := by rw [h1val, sub_self, norm_zero]
      rw [norm_Ex_sub_one] at hsub
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have hqpos : (0 : ℝ) < q := by linarith
      have hhalf : |(1 : ℝ) / q| ≤ 1 / 2 := by
        rw [abs_of_pos (one_div_pos.mpr hqpos)]
        exact one_div_le_one_div_of_le (by norm_num) hq2
      have hsin := two_integerDistance_le_abs_sin (1 / (q : ℝ))
      rw [integerDistance_eq_abs_of_le_half hhalf, abs_of_pos (one_div_pos.mpr hqpos)] at hsin
      have hpos : (0 : ℝ) < 2 * (1 / (q : ℝ)) := by positivity
      linarith
    exact AddChar.sum_eq_zero_of_ne_one hne1
  rw [h1, h2, hzero, zero_sub]

/-- Exact single-frequency Gauss-sum character identity for any prime `q`, reduced `b`,
and integer `m` not divisible by `q`. -/
theorem phase_unit_eq_gauss_char_sum {q b m : ℕ} [NeZero q] (hq : q.Prime) (hb : b.Coprime q)
    (hm : ¬ q ∣ m) :
    Ex ((m : ℝ) * ((b : ℝ) / q)) =
      -(1 : ℂ) / (q.totient : ℂ) +
        (∑ χ ∈ nonprincipalChars q,
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * χ (m : ZMod q)) / (q.totient : ℂ) := by
  classical
  have hphi : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hq.pos).ne'
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime b hb
  have hu : (u : ZMod q) = (b : ZMod q) := ZMod.coe_unitOfCoprime b hb
  have hsum_all :
      (∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * ∑ v : (ZMod q)ˣ,
          χ⁻¹ (v : ZMod q) * ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q))) =
      (q.totient : ℂ) * ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q,
          χ (u : ZMod q) * (χ⁻¹ (v : ZMod q) * ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q)))) =
        ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q)) *
          (if v = u then (q.totient : ℂ) else 0) := by
      intro v
      rw [← charOrthUnits v u, Finset.mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [← MulChar.star_apply']
      ring
    simp_rw [hinner]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have hsplit_all :
      (∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * ∑ v : (ZMod q)ˣ,
          χ⁻¹ (v : ZMod q) * ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q))) =
      (-1 : ℂ) + ∑ χ ∈ nonprincipalChars q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * χ (m : ZMod q) := by
    rw [← add_sum_erase Finset.univ _ (mem_univ (1 : DirichletCharacter ℂ q))]
    have h1 : (1 : DirichletCharacter ℂ q) (u : ZMod q) *
        (∑ v : (ZMod q)ˣ, (1 : DirichletCharacter ℂ q)⁻¹ (v : ZMod q) *
          ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q))) = -1 := by
      rw [MulChar.one_apply u.isUnit, one_mul, inv_one]
      have hsimp : (∑ v : (ZMod q)ˣ, (1 : DirichletCharacter ℂ q) (v : ZMod q) *
          ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q))) =
          ∑ v : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (v : ZMod q)) := by
        refine sum_congr rfl fun v _ => by rw [MulChar.one_apply v.isUnit, one_mul]
      rw [hsimp]
      exact sum_units_stdAddChar_eq_neg_one hq hm
    have hset : (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 = nonprincipalChars q := by
      ext χ; simp [mem_nonprincipalChars]
    rw [h1, hset]
    congr 1
    refine sum_congr rfl fun χ hχ => ?_
    have hne1 : χ ≠ 1 := mem_nonprincipalChars.mp hχ
    have hprim : χ.IsPrimitive := prime_isPrimitive_of_ne_one hq hne1
    rw [shift_eq_char_mul_gauss hprim m, hu]
    ring
  have hstd : ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)) = Ex ((m : ℝ) * ((b : ℝ) / q)) := by
    rw [hu, stdAddChar_mul_eq_Ex]
  rw [hstd] at hsum_all
  have heq : (q.totient : ℂ) * Ex ((m : ℝ) * ((b : ℝ) / q)) =
      (-1 : ℂ) + ∑ χ ∈ nonprincipalChars q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * χ (m : ZMod q) := by
    rw [← hsum_all, hsplit_all]
  calc
    Ex ((m : ℝ) * ((b : ℝ) / q))
        = ((q.totient : ℂ) * Ex ((m : ℝ) * ((b : ℝ) / q))) / (q.totient : ℂ) := by
            rw [mul_div_cancel_left₀ _ hphi]
    _ = ((-1 : ℂ) + ∑ χ ∈ nonprincipalChars q,
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * χ (m : ZMod q)) / (q.totient : ℂ) := by
            rw [heq]
    _ = -(1 : ℂ) / (q.totient : ℂ) +
          (∑ χ ∈ nonprincipalChars q,
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * χ (m : ZMod q)) / (q.totient : ℂ) := by
            rw [add_div]

/-- Exact Phase-Preserving Gauss-Sum Character Expansion for any complex sequence `c : ℕ → ℂ`
at any prime modulus `q` and reduced numerator `b`. -/
theorem expSum_eq_principal_add_phasePreservingCharSum (N q b : ℕ) (hq : q.Prime)
    (hb : b.Coprime q) (c : ℕ → ℂ) :
    expSum N c ((b : ℝ) / q) = principalCoeff N q c + phasePreservingCharSum N q b c := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [expSum_eq_Ex]
  have hsplit := (sum_filter_add_sum_filter_not (range N) (fun m => q ∣ m)
    (fun m => c m * Ex ((m : ℝ) * ((b : ℝ) / q)))).symm
  rw [hsplit]
  have hdiv : (∑ m ∈ (range N).filter (fun m => q ∣ m), c m * Ex ((m : ℝ) * ((b : ℝ) / q))) =
      ∑ m ∈ (range N).filter (fun m => q ∣ m), c m := by
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨t, ht⟩ := (mem_filter.mp hm).2
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hphase : (m : ℝ) * ((b : ℝ) / q) = (((t * b : ℕ) : ℤ) : ℝ) := by
      rw [ht]; push_cast; field_simp
    rw [hphase, Ex_int, mul_one]
  have hndiv : (∑ m ∈ (range N).filter (fun m => ¬ q ∣ m), c m * Ex ((m : ℝ) * ((b : ℝ) / q))) =
      -(∑ m ∈ (range N).filter (fun m => ¬ q ∣ m), c m) / (q.totient : ℂ) +
        phasePreservingCharSum N q b c := by
    have hterm : ∀ m ∈ (range N).filter (fun m => ¬ q ∣ m),
        c m * Ex ((m : ℝ) * ((b : ℝ) / q)) =
        -(c m) / (q.totient : ℂ) +
          (∑ χ ∈ nonprincipalChars q,
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * (c m * χ (m : ZMod q))) / (q.totient : ℂ) := by
      intro m hm
      rw [phase_unit_eq_gauss_char_sum hq hb (mem_filter.mp hm).2, mul_add]
      congr 1
      · ring
      · rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine sum_congr rfl fun χ _ => by ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    rw [phasePreservingCharSum_of_ne_zero]
    congr 1
    refine sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold charSum
    rw [Nat.zero_add, Nat.Ico_zero_eq_range]
    apply sum_subset (filter_subset _ _)
    intro m _ hnot
    have hdvd : q ∣ m := by
      by_contra hnd
      exact hnot (mem_filter.mpr ⟨‹m ∈ range N›, hnd⟩)
    have hzero : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hdvd
    have hnu : ¬ IsUnit (0 : ZMod q) := by
      rw [isUnit_zero_iff]
      have : Fact q.Prime := ⟨hq⟩
      exact zero_ne_one
    rw [hzero, MulChar.map_nonunit _ hnu, mul_zero]
  rw [hdiv, hndiv]
  unfold principalCoeff
  ring

/-- Exact Multiplicative Parseval Splitting of `denominatorEnergy N q c` into its principal-character
component and the exact unweighted sum of `‖charSum c 0 N q χ‖^2` over nonprincipal characters. -/
theorem denominatorEnergy_eq_principal_add_nonprincipal_chars (N q : ℕ) (hq : q.Prime)
    (c : ℕ → ℂ) :
    GoldbachWorstNumerator.denominatorEnergy N q c =
      (q.totient : ℝ) * ‖principalCoeff N q c‖ ^ 2 +
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.pos
  have hphi_ne : (q.totient : ℝ) ≠ 0 := hphi_pos.ne'
  set b : (ZMod q)ˣ → ℂ := addSum c 0 N q
  have hp := charParseval_normSq (n := q) b
  have hE : (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) = GoldbachWorstNumerator.denominatorEnergy N q c := by
    have hstep : ∀ u : (ZMod q)ˣ, ‖b u‖ ^ 2 = ‖expSum N c ((u.val.val : ℝ) / q)‖ ^ 2 := by
      intro u
      dsimp only [b]
      rw [addSum_eq_Ex, expSum_eq_Ex, Nat.zero_add, Nat.Ico_zero_eq_range]
    simp_rw [hstep]
    exact sum_units_val q (fun a => ‖expSum N c ((a : ℝ) / q)‖ ^ 2)
  rw [hE] at hp
  have h1 : unitCharSum b 1 = (q.totient : ℂ) * principalCoeff N q c := by
    unfold unitCharSum b addSum
    rw [Nat.zero_add, Nat.Ico_zero_eq_range]
    have hsimp : (∑ u : (ZMod q)ˣ, (∑ k ∈ range N, c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) *
        (1 : DirichletCharacter ℂ q) (u : ZMod q)) =
        ∑ k ∈ range N, c k * ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) := by
      have h1u : ∀ u : (ZMod q)ˣ,
          (∑ k ∈ range N, c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) *
            (1 : DirichletCharacter ℂ q) (u : ZMod q) =
          ∑ k ∈ range N, c k * ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) := fun u => by
        rw [MulChar.one_apply u.isUnit, mul_one]
      simp_rw [h1u]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    rw [hsimp, ← sum_filter_add_sum_filter_not (range N) (fun k => q ∣ k)]
    have hdiv : (∑ k ∈ (range N).filter (fun k => q ∣ k),
        c k * ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) =
        (q.totient : ℂ) * ∑ k ∈ (range N).filter (fun k => q ∣ k), c k := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk0 : (k : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff k q).mpr (mem_filter.mp hk).2
      rw [hk0]
      simp [ZMod.card_units_eq_totient, mul_comm]
    have hndiv : (∑ k ∈ (range N).filter (fun k => ¬ q ∣ k),
        c k * ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q))) =
        -(∑ k ∈ (range N).filter (fun k => ¬ q ∣ k), c k) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_units_stdAddChar_eq_neg_one hq (mem_filter.mp hk).2]
      ring
    rw [hdiv, hndiv]
    unfold principalCoeff
    have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_ne
    field_simp [hphiC]
    ring
  have hsplit : (∑ χ : DirichletCharacter ℂ q, ‖unitCharSum b χ‖ ^ 2) =
      ‖unitCharSum b 1‖ ^ 2 + ∑ χ ∈ nonprincipalChars q, ‖unitCharSum b χ‖ ^ 2 := by
    rw [← add_sum_erase Finset.univ _ (mem_univ (1 : DirichletCharacter ℂ q))]
    congr 1
    have hset : (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 = nonprincipalChars q := by
      ext χ; simp [mem_nonprincipalChars]
    rw [hset]
  have hnonprinc : (∑ χ ∈ nonprincipalChars q, ‖unitCharSum b χ‖ ^ 2) =
      (q : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
    rw [nonprincipalChars_eq_primChars hq, ← sum_prim_inv q (fun χ => ‖unitCharSum b χ‖ ^ 2),
      Finset.mul_sum]
    refine sum_congr rfl fun χ hχ => ?_
    have hprim : χ.IsPrimitive := by simpa [primChars] using hχ
    exact (n_mul_norm_charSum_sq hprim c 0 N).symm
  rw [hsplit, h1, norm_mul, Complex.norm_natCast, mul_pow, hnonprinc] at hp
  have hdiv := congrArg (fun x : ℝ => x / (q.totient : ℝ)) hp
  rw [mul_div_cancel_left₀ _ hphi_ne] at hdiv
  rw [← hdiv]
  field_simp [hphi_ne]

/-- Exact Phase-Destroying Character-Triangle Barrier: dropping Gauss-sum phases inside the
character expansion (`(sqrt q / φ(q)) * ∑_{χ ≠ 1} ‖charSum c χ‖`) is bounded BELOW by
`(denominatorEnergy - φ(q) * ‖principalCoeff‖^2) / (sqrt q * M)` whenever every nonprincipal
character sum has norm `≤ M`. Under GRH (`M ≍ N^(1/2) log^2 N`) and typical `denominatorEnergy ≍ N^(3/2)`,
this forces the phase-destroying triangle bound to stay `≫ N^(3/4) / log^2 N` pointwise
(and `≫ N^2 / log^5 N` in quadratic mean), proving that phase cancellation among Gauss sums
is indispensable. -/
theorem phase_destroying_char_l1_lower (N q : ℕ) (hq : q.Prime) (c : ℕ → ℂ)
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ≤ M) :
    (GoldbachWorstNumerator.denominatorEnergy N q c -
      (q.totient : ℝ) * ‖principalCoeff N q c‖ ^ 2) / (Real.sqrt q * M) ≤
      (Real.sqrt q / (q.totient : ℝ)) *
        ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq.pos
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.pos
  have hpars := denominatorEnergy_eq_principal_add_nonprincipal_chars N q hq c
  have hsum_le : (∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2) ≤
      M * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun χ hχ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hbound χ hχ) (norm_nonneg _)
  have hdiff : GoldbachWorstNumerator.denominatorEnergy N q c -
      (q.totient : ℝ) * ‖principalCoeff N q c‖ ^ 2 =
      ((q : ℝ) / (q.totient : ℝ)) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
    linarith
  rw [hdiff, div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hqpos) hM)]
  have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
  calc
    ((q : ℝ) / (q.totient : ℝ)) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2
        ≤ ((q : ℝ) / (q.totient : ℝ)) * (M * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((Real.sqrt q * Real.sqrt q) / (q.totient : ℝ)) *
          (M * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) := by rw [hsq]
    _ = (Real.sqrt q / (q.totient : ℝ)) *
          (∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) * (Real.sqrt q * M) := by ring

/-- Exact Cauchy-Schwarz ceiling on the phase-preserving character sum: dropping Gauss-sum phases
and applying Cauchy-Schwarz over `nonprincipalChars q` saturates identically at
`denominatorEnergy N q c`. -/
theorem phase_preserving_char_cauchy_schwarz_ceiling (N q b : ℕ) (hq : q.Prime) (c : ℕ → ℂ) :
    ‖phasePreservingCharSum N q b c‖ ^ 2 ≤
      ((Real.sqrt q / (q.totient : ℝ)) *
        ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) ^ 2 ∧
    ((Real.sqrt q / (q.totient : ℝ)) *
        ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) ^ 2 ≤
      GoldbachWorstNumerator.denominatorEnergy N q c := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq.pos
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.pos
  have htri : ‖phasePreservingCharSum N q b c‖ ≤
      (Real.sqrt q / (q.totient : ℝ)) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ := by
    rw [phasePreservingCharSum_of_ne_zero]
    rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hphi_pos.le
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hne1 : χ ≠ 1 := mem_nonprincipalChars.mp hχ
    have hprim : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact prime_isPrimitive_of_ne_one hq hne1
    rw [norm_mul, norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hprim]
    have hχle : ‖χ (b : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    calc Real.sqrt q * ‖χ (b : ZMod q)‖ * ‖charSum c 0 N q χ‖
        ≤ Real.sqrt q * 1 * ‖charSum c 0 N q χ‖ := by
          gcongr
      _ = Real.sqrt q * ‖charSum c 0 N q χ‖ := by ring
  constructor
  · exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  · have hcard : ((nonprincipalChars q).card : ℝ) ≤ (q.totient : ℝ) := by
      have hc : (nonprincipalChars q).card ≤ Fintype.card (DirichletCharacter ℂ q) :=
        card_le_univ _
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hc
      exact_mod_cast hc
    have hcs := sq_sum_le_card_mul_sum_sq (s := nonprincipalChars q)
      (f := fun χ => ‖charSum c 0 N q χ‖)
    have hpars := denominatorEnergy_eq_principal_add_nonprincipal_chars N q hq c
    have hnn : 0 ≤ (q.totient : ℝ) * ‖principalCoeff N q c‖ ^ 2 := by positivity
    calc
      ((Real.sqrt q / (q.totient : ℝ)) *
          ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) ^ 2
          = ((q : ℝ) / (q.totient : ℝ) ^ 2) *
              (∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hqpos.le]
      _ ≤ ((q : ℝ) / (q.totient : ℝ) ^ 2) *
            (((nonprincipalChars q).card : ℝ) *
              ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ ((q : ℝ) / (q.totient : ℝ) ^ 2) *
            ((q.totient : ℝ) * ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2) := by
            gcongr
      _ = ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ nonprincipalChars q, ‖charSum c 0 N q χ‖ ^ 2 := by
            field_simp [hphi_pos.ne']
      _ ≤ GoldbachWorstNumerator.denominatorEnergy N q c := by linarith

/-- Pointwise bound on the principal-character term of `primeWeight` on `band N`:
`‖principalCoeff N q primeWeight‖ ≤ log N + 4 * (log 4 + 4) * sqrt N`. -/
theorem prime_principalCoeff_bound {N q : ℕ} (hN : 2 ≤ N) (hq : q ∈ band N) :
    ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ≤
      Real.log N + 4 * (Real.log 4 + 4) * Real.sqrt N := by
  have hp : Nat.Prime q := (mem_filter.mp hq).2.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hphi_ge : Real.sqrt N ≤ 4 * (q.totient : ℝ) := by
    have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have h4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
    have hmin : Real.sqrt N ≤ 2 * (q : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
  have hdiv : ‖∑ m ∈ (range N).filter (fun m => q ∣ m), GoldbachWorstNumerator.primeWeight m‖ ≤
      Real.log N := by
    have hsub : (∑ m ∈ (range N).filter (fun m => q ∣ m), GoldbachWorstNumerator.primeWeight m) =
        if q ∈ range N then GoldbachWorstNumerator.primeWeight q else 0 := by
      by_cases hqN : q ∈ range N
      · rw [ite_eq_left hqN]
        refine Finset.sum_eq_single q ?_ ?_
        · intro m hm hmq
          obtain ⟨_, hqm⟩ := mem_filter.mp hm
          by_cases hmp : m.Prime
          · exfalso
            rcases hmp.eq_one_or_self_of_dvd q hqm with h1 | heq
            · exact hp.ne_one h1
            · exact hmq heq.symm
          · simp [GoldbachWorstNumerator.primeWeight, hmp]
        · intro hnot
          exact absurd (mem_filter.mpr ⟨hqN, dvd_refl q⟩) hnot
      · rw [ite_eq_right hqN]
        refine sum_eq_zero fun m hm => ?_
        obtain ⟨hmN, hqm⟩ := mem_filter.mp hm
        by_cases hmp : m.Prime
        · exfalso
          rcases hmp.eq_one_or_self_of_dvd q hqm with h1 | heq
          · exact hp.ne_one h1
          · exact hqN (heq ▸ hmN)
        · simp [GoldbachWorstNumerator.primeWeight, hmp]
    rw [hsub]
    split_ifs with hqN
    · rw [GoldbachWorstNumerator.primeWeight, ite_eq_left hp, GoldbachWorstNumerator.mangoldt,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hqlt : q < N := mem_range.mp hqN
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.2 hp.pos) (by exact_mod_cast hqlt.le))
    · simpa using hlog0
  have hndiv : ‖(∑ m ∈ (range N).filter (fun m => ¬ q ∣ m),
        GoldbachWorstNumerator.primeWeight m) / (q.totient : ℂ)‖ ≤
      4 * (Real.log 4 + 4) * Real.sqrt N := by
    rw [norm_div, Complex.norm_natCast]
    have hnum : ‖∑ m ∈ (range N).filter (fun m => ¬ q ∣ m),
        GoldbachWorstNumerator.primeWeight m‖ ≤ (Real.log 4 + 4) * (N : ℝ) := by
      calc
        _ ≤ ∑ m ∈ (range N).filter (fun m => ¬ q ∣ m),
              ‖GoldbachWorstNumerator.primeWeight m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ range N, ArithmeticFunction.vonMangoldt m := by
            refine (sum_le_sum fun m _ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
            by_cases hmp : m.Prime
            · rw [GoldbachWorstNumerator.primeWeight, ite_eq_left hmp,
                GoldbachWorstNumerator.mangoldt, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            · simp [GoldbachWorstNumerator.primeWeight, hmp, ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.sum_range_vonMangoldt_le N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hphi_pos]
    calc
      _ ≤ (Real.log 4 + 4) * (N : ℝ) := hnum
      _ = (Real.log 4 + 4) * (Real.sqrt N * Real.sqrt N) := by rw [Real.mul_self_sqrt hNpos.le]
      _ ≤ (Real.log 4 + 4) * (Real.sqrt N * (4 * (q.totient : ℝ))) := by
            gcongr
      _ = 4 * (Real.log 4 + 4) * Real.sqrt N * (q.totient : ℝ) := by ring
  unfold principalCoeff
  exact (norm_sub_le _ _).trans (add_le_add hdiv hndiv)

/-- Exact lossless equivalence between the frozen target `L-goldbach-worst-numerator-quadratic-mean`
and the phase-preserving nonprincipal Gauss-sum character bound over `lowBand N`. -/
theorem phase_preserving_char_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N,
        ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  dsimp only
  have hprinc_ev : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      (∑ q ∈ band N, ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    intro δ hδ
    let C : ℝ := (1 + 4 * (Real.log 4 + 4)) ^ 2
    have hC : 0 < C := by dsimp [C]; positivity
    have h5 : (0 : ℝ) < 5 / 12 + δ := by positivity
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop h5).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop C))
    refine ⟨max K₁ 2, ?_⟩
    intro N hN hN2
    have hNK₁ : K₁ ≤ N := (le_max_left K₁ 2).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog_le : Real.log (N : ℝ) ≤ Real.sqrt N := by
      have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hNpos)).trans (by linarith)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt N) := by
        rw [Real.log_sqrt hNpos.le]; ring
      have h3 : Real.log (Real.sqrt (Real.sqrt N)) ≤ Real.sqrt (Real.sqrt N) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hNpos))).trans (by linarith)
      have h4 : Real.log (N : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt N)) := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hNpos.le]; ring
      have h5' : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hsub : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hx : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
        have hlt : Real.log (Real.sqrt N) ≤ Real.sqrt N - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hNpos)
        rw [← Real.sqrt_eq_rpow]
        have hlog2 : Real.log (Real.sqrt N) ≤ Real.sqrt N / 2 := by
          have : Real.log (Real.sqrt (Real.sqrt N)) ≤ Real.sqrt (Real.sqrt N) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hNpos))
          have hsq : Real.sqrt (Real.sqrt N) ^ 2 = Real.sqrt N :=
            Real.sq_sqrt (Real.sqrt_nonneg _)
          have hlog_eq : Real.log (Real.sqrt N) = 2 * Real.log (Real.sqrt (Real.sqrt N)) := by
            rw [Real.log_sqrt (Real.sqrt_nonneg _)]; ring
          nlinarith [sq_nonneg (Real.sqrt (Real.sqrt N) - 2)]
        linarith
      rwa [← Real.sqrt_eq_rpow] at hsub
    have hpt : ∀ q ∈ band N,
        ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2 ≤ C * (N : ℝ) := by
      intro q hq
      have hb := prime_principalCoeff_bound hN2 hq
      have h1 : ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ≤
          (1 + 4 * (Real.log 4 + 4)) * Real.sqrt N := by linarith
      calc
        _ ≤ ((1 + 4 * (Real.log 4 + 4)) * Real.sqrt N) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C * Real.sqrt N ^ 2 := by dsimp [C]; ring
        _ = C * (N : ℝ) := by rw [Real.sq_sqrt hNpos.le]
    have hC_le : C ≤ (N : ℝ) ^ (5 / 12 + δ : ℝ) := hK₁ N hNK₁
    have hexp : Real.sqrt N * (N : ℝ) * (N : ℝ) ^ (5 / 12 + δ : ℝ) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    calc
      (∑ q ∈ band N, ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2)
          ≤ ∑ _q ∈ band N, (C * (N : ℝ)) := sum_le_sum hpt
      _ = ((band N).card : ℝ) * (C * (N : ℝ)) := by simp
      _ ≤ Real.sqrt N * (C * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (by positivity)
      _ = Real.sqrt N * (N : ℝ) * C := by ring
      _ ≤ Real.sqrt N * (N : ℝ) * (N : ℝ) ^ (5 / 12 + δ : ℝ) :=
            mul_le_mul_of_nonneg_left hC_le (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp
  have hhp_ev : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N, ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    intro δ hδ
    obtain ⟨K, hK⟩ := GoldbachWorstNumerator.higherPower_eventually
    refine ⟨max K 2, ?_⟩
    intro N hN hN2 a ha
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (hK N ((le_max_left K 2).trans hN) hN2 a ha).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (7 / 4 : ℝ) ≤ 23 / 12 + δ))
  have hnorm_sq_add : ∀ z w : ℂ, ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hnorm_sq_sub : ∀ z w : ℂ, ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hsplit_pw : ∀ (N : ℕ) (x : ℝ),
      mangoldtSum N x = expSum N GoldbachWorstNumerator.primeWeight x +
        expSum N GoldbachWorstNumerator.higherPowerWeight x := by
    intro N x
    unfold mangoldtSum expSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hp : m.Prime <;>
      simp [GoldbachWorstNumerator.primeWeight, GoldbachWorstNumerator.higherPowerWeight,
        mangoldt, GoldbachWorstNumerator.mangoldt, hp]
  constructor
  · intro htarget δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := htarget (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hhp_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := hprinc_ev (δ / 2) hδ2
    obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (10 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ K₄), ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h3 := hK₃ N ((le_trans (le_max_left K₃ K₄) (le_max_right _ _)).trans hN) hN2
    have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₄ N ((le_trans (le_max_right K₃ K₄) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ band N,
        ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2 ≤
          4 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
          4 * ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2 := by
      intro q hq
      have hp : Nat.Prime q := (mem_filter.mp hq).2.1
      have hcop : (a q).Coprime q := (ha q hp).2
      have hex := expSum_eq_principal_add_phasePreservingCharSum N q (a q) hp hcop
        GoldbachWorstNumerator.primeWeight
      have hph : phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight =
          expSum N GoldbachWorstNumerator.primeWeight ((a q : ℝ) / q) -
            principalCoeff N q GoldbachWorstNumerator.primeWeight := by
        linear_combination -hex
      have hpw : expSum N GoldbachWorstNumerator.primeWeight ((a q : ℝ) / q) =
          mangoldtSum N ((a q : ℝ) / q) -
            expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q) := by
        linear_combination -(hsplit_pw N ((a q : ℝ) / q))
      have ha1 := hnorm_sq_sub (expSum N GoldbachWorstNumerator.primeWeight ((a q : ℝ) / q))
        (principalCoeff N q GoldbachWorstNumerator.primeWeight)
      have ha2 := hnorm_sq_sub (mangoldtSum N ((a q : ℝ) / q))
        (expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q))
      rw [hph, hpw]
      rw [hpw] at ha1
      linarith
    calc
      (∑ q ∈ lowBand N,
        ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2)
          ≤ ∑ q ∈ band N,
              ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ q ∈ band N,
            (4 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
              4 * ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2) :=
            sum_le_sum hpt
      _ = 4 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) +
            4 * (∑ q ∈ band N, ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2) +
            2 * (∑ q ∈ band N, ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2) := by
            simp only [sum_add_distrib, ← mul_sum]
      _ ≤ 10 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
  · intro hchar
    apply lowBand_suffices_for_target
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := hchar (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hhp_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := hprinc_ev (δ / 2) hδ2
    obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (10 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ K₄), ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N,
        ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
    have h3 : (∑ q ∈ lowBand N,
        ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₃ N ((le_trans (le_max_left K₃ K₄) (le_max_right _ _)).trans hN) hN2)
    have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₄ N ((le_trans (le_max_right K₃ K₄) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ lowBand N,
        ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤
          4 * ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2 +
          4 * ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2 +
          2 * ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2 := by
      intro q hq
      have hqB : q ∈ band N := (mem_filter.mp hq).1
      have hp : Nat.Prime q := (mem_filter.mp hqB).2.1
      have hcop : (a q).Coprime q := (ha q hp).2
      have hex := expSum_eq_principal_add_phasePreservingCharSum N q (a q) hp hcop
        GoldbachWorstNumerator.primeWeight
      have ha1 := hnorm_sq_add (expSum N GoldbachWorstNumerator.primeWeight ((a q : ℝ) / q))
        (expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q))
      have ha2 := hnorm_sq_add (principalCoeff N q GoldbachWorstNumerator.primeWeight)
        (phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight)
      rw [hsplit_pw, hex]
      rw [hex] at ha1
      linarith
    calc
      (∑ q ∈ lowBand N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2)
          ≤ ∑ q ∈ lowBand N,
              (4 * ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2 +
                4 * ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2 +
                2 * ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2) :=
            sum_le_sum hpt
      _ = 4 * (∑ q ∈ lowBand N,
              ‖phasePreservingCharSum N q (a q) GoldbachWorstNumerator.primeWeight‖ ^ 2) +
            4 * (∑ q ∈ lowBand N, ‖principalCoeff N q GoldbachWorstNumerator.primeWeight‖ ^ 2) +
            2 * (∑ q ∈ lowBand N,
              ‖expSum N GoldbachWorstNumerator.higherPowerWeight ((a q : ℝ) / q)‖ ^ 2) := by
            simp only [sum_add_distrib, ← mul_sum]
      _ ≤ 10 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring

/-- Factored Dirichlet-character polynomial attached to `doublePrimeTail N`:
`∑_{2 ≤ k ≤ ⌊N^(7/24)⌋} χ(k) ∑_{⌊N^(17/24)⌋ < p ≤ N/k, p prime} (log p) χ(p)`. -/
noncomputable def tailCharPoly (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ k ∈ Ioc 1 (cut7_24 N),
    χ (k : ZMod q) *
      ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) * χ (p : ZMod q)

/-- Phase-preserving factored character sum for `doublePrimeTail N`. -/
noncomputable def doublePrimeTailCharSum (N q b : ℕ) : ℂ :=
  if h : q = 0 then 0
  else
    letI : NeZero q := ⟨h⟩
    (∑ χ ∈ nonprincipalChars q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * tailCharPoly N q χ) / (q.totient : ℂ)

private lemma doublePrimeTailCharSum_of_ne_zero (N q b : ℕ) [NeZero q] :
    doublePrimeTailCharSum N q b =
      (∑ χ ∈ nonprincipalChars q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) * tailCharPoly N q χ) / (q.totient : ℂ) := by
  unfold doublePrimeTailCharSum
  rw [dite_eq_right (NeZero.ne q)]

/-- Total positive logarithmic mass of `doublePrimeTail N`. -/
noncomputable def doublePrimeTailMass (N : ℕ) : ℝ :=
  ∑ k ∈ Ioc 1 (cut7_24 N),
    ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, Real.log (p : ℕ)

/-- Exact zero-divisibility factored phase-preserving Gauss-sum expansion of `doublePrimeTail N`
for every `N ≥ 32`, `q ∈ band N`, and reduced `b`. Because every `2 ≤ k ≤ ⌊N^(7/24)⌋ < q`
and every prime `p > ⌊N^(17/24)⌋ ≥ q` is automatically coprime to `q`, no divisibility correction
terms arise. -/
theorem doublePrimeTail_eq_gauss_char_expansion {N q b : ℕ} (hN : 32 ≤ N) (hq : q ∈ band N)
    (hb : b.Coprime q) :
    doublePrimeTail N ((b : ℝ) / q) =
      -((doublePrimeTailMass N : ℂ) / (q.totient : ℂ)) + doublePrimeTailCharSum N q b := by
  classical
  have hp : Nat.Prime q := (mem_filter.mp hq).2.1
  have : NeZero q := ⟨hp.ne_zero⟩
  have hKlt : cut7_24 N < q := cut7_24_lt_band_prime hN hq
  have hq_le_V : q ≤ cut17_24 N := by
    have hqsq : q ≤ N.sqrt := (mem_Icc.mp (mem_filter.mp hq).1).2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h1 : (q : ℝ) ≤ Real.sqrt N :=
      (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hqsq).trans Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt N ≤ (N : ℝ) ^ (17 / 24 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact Nat.le_floor (h1.trans h2)
  have hterm : ∀ k ∈ Ioc 1 (cut7_24 N), ∀ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
      (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ)) =
        -((Real.log (p : ℕ) : ℂ) / (q.totient : ℂ)) +
          (∑ χ ∈ nonprincipalChars q,
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) *
              (χ (k : ZMod q) * ((Real.log (p : ℕ) : ℂ) * χ (p : ZMod q)))) / (q.totient : ℂ) := by
    intro k hk p hp'
    have hk_pos : 0 < k := by have := (mem_Ioc.mp hk).1; omega
    have hk_lt : k < q := lt_of_le_of_lt (mem_Ioc.mp hk).2 hKlt
    have hnd_k : ¬ q ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
    have hp_prime : p.Prime := (mem_filter.mp hp').2
    have hp_gt : q < p := lt_of_le_of_lt hq_le_V (mem_Ioc.mp (mem_filter.mp hp').1).1
    have hnd_p : ¬ q ∣ p := by
      intro hd
      rcases hp_prime.eq_one_or_self_of_dvd q hd with h1 | heq
      · exact hp.ne_one h1
      · omega
    have hnd_kp : ¬ q ∣ (k * p) := fun hd =>
      (hp.dvd_mul.mp hd).elim hnd_k hnd_p
    have hphase_eq : OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ)) =
        Ex (((k * p : ℕ) : ℝ) * ((b : ℝ) / q)) := by
      unfold OAI.Problem337.RealPhase.phase Ex
      congr 1; push_cast; ring
    rw [hphase_eq, phase_unit_eq_gauss_char_sum hp hb hnd_kp, mul_add]
    congr 1
    · ring
    · rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun χ _ => ?_
      rw [Nat.cast_mul, map_mul]
      ring
  rw [doublePrimeTailCharSum_of_ne_zero]
  unfold doublePrimeTail doublePrimeTailMass tailCharPoly
  have hinner : ∀ k ∈ Ioc 1 (cut7_24 N),
      (∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))) =
      -((∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, (Real.log (p : ℕ) : ℂ)) / (q.totient : ℂ)) +
        (∑ χ ∈ nonprincipalChars q,
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (b : ZMod q) *
            (χ (k : ZMod q) * ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
              (Real.log (p : ℕ) : ℂ) * χ (p : ZMod q))) / (q.totient : ℂ) := by
    intro k hk
    rw [sum_congr rfl (hterm k hk), sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun χ _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_congr rfl hinner, sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  · push_cast; rfl
  · congr 1
    refine sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum]

/-- Exact lossless equivalence between the frozen target `L-goldbach-worst-numerator-quadratic-mean`
and the factored phase-preserving character sum `doublePrimeTailCharSum` over `lowBand N`. -/
theorem doublePrimeTail_char_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N, ‖doublePrimeTailCharSum N q (a q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  rw [double_prime_tail_reduction_iff]
  have hmass : ∀ N : ℕ, 2 ≤ N →
      doublePrimeTailMass N ≤ (Real.log 4 + 4) * (N : ℝ) * ((harmonic N : ℝ)) := by
    intro N hN
    unfold doublePrimeTailMass
    have hK_le : cut7_24 N ≤ N := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (7 / 24 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    have hinner : ∀ k ∈ Ioc 1 (cut7_24 N),
        (∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, Real.log (p : ℕ)) ≤
          (Real.log 4 + 4) * ((N : ℝ) / (k : ℝ)) := by
      intro k hk
      have hkpos : (0 : ℝ) < k := by
        have := (mem_Ioc.mp hk).1; exact_mod_cast (show 0 < k by omega)
      have hsub : (Ioc (cut17_24 N) (N / k)).filter Nat.Prime ⊆ range (N / k + 1) := by
        intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hp).1).2)
      have hle1 : (∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, Real.log (p : ℕ)) ≤
          ∑ m ∈ range (N / k + 1), ArithmeticFunction.vonMangoldt m := by
        calc
          _ = ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
              sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime
                (mem_filter.mp hp).2).symm
          _ ≤ ∑ m ∈ range (N / k + 1), ArithmeticFunction.vonMangoldt m :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hcheb : (∑ m ∈ range (N / k + 1), ArithmeticFunction.vonMangoldt m) ≤
          (Real.log 4 + 4) * ((N / k : ℕ) : ℝ) := by
        have := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N / k))
        have heq : Chebyshev.psi ((N / k : ℕ) : ℝ) =
            ∑ m ∈ range (N / k + 1), ArithmeticFunction.vonMangoldt m := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]
        rw [← heq]
        exact this
      have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := Nat.cast_div_le
      exact hle1.trans (hcheb.trans (mul_le_mul_of_nonneg_left hdiv (by positivity)))
    have hharm : (∑ k ∈ Ioc 1 (cut7_24 N), (1 : ℝ) / (k : ℝ)) ≤ (harmonic N : ℝ) := by
      have heq : (harmonic N : ℝ) = ∑ k ∈ Icc 1 N, ((k : ℝ)⁻¹) := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      rw [heq]
      have hsub : Ioc 1 (cut7_24 N) ⊆ Icc 1 N := by
        intro k hk
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
        exact mem_Icc.mpr ⟨by omega, h2.trans hK_le⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq
        (sum_congr rfl fun k _ => one_div (k : ℝ))
    calc
      (∑ k ∈ Ioc 1 (cut7_24 N),
        ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime, Real.log (p : ℕ))
          ≤ ∑ k ∈ Ioc 1 (cut7_24 N), (Real.log 4 + 4) * ((N : ℝ) / (k : ℝ)) :=
            sum_le_sum hinner
      _ = (Real.log 4 + 4) * (N : ℝ) * ∑ k ∈ Ioc 1 (cut7_24 N), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun k _ => by ring
      _ ≤ (Real.log 4 + 4) * (N : ℝ) * (harmonic N : ℝ) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
  have hprinc_ev : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      (∑ q ∈ band N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    intro δ hδ
    let C : ℝ := (4 * (Real.log 4 + 4)) ^ 2
    have hC : 0 < C := by dsimp [C]; positivity
    have h5 : (0 : ℝ) < 5 / 12 + δ := by positivity
    have hlit := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) h5).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / (4 * C) by positivity)
    have hlog1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlit.and hlog1)
    refine ⟨max K 2, ?_⟩
    intro N hN hN2
    obtain ⟨hbd, hlogN1⟩ := hK N ((le_max_left K 2).trans hN)
    change 1 ≤ Real.log (N : ℝ) at hlogN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hharm_le : (harmonic N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 := harmonic_le_one_add_log N
      linarith
    have hmass_nn : 0 ≤ doublePrimeTailMass N := by
      unfold doublePrimeTailMass
      refine sum_nonneg fun k _ => sum_nonneg fun p hp => ?_
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hmass_le : doublePrimeTailMass N ≤ (Real.log 4 + 4) * (N : ℝ) * (2 * Real.log (N : ℝ)) :=
      (hmass N hN2).trans (mul_le_mul_of_nonneg_left hharm_le (by positivity))
    have hpt : ∀ q ∈ band N,
        ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2 ≤
          4 * C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      intro q hq
      have hp : Nat.Prime q := (mem_filter.mp hq).2.1
      have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
      have hphi_ge : Real.sqrt N ≤ 4 * (q.totient : ℝ) := by
        have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
        have h4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
        have hmin : Real.sqrt N ≤ 2 * (q : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
      have hdiv : doublePrimeTailMass N / (q.totient : ℝ) ≤
          2 * (4 * (Real.log 4 + 4)) * Real.sqrt N * Real.log (N : ℝ) := by
        rw [div_le_iff₀ hphi_pos]
        calc
          doublePrimeTailMass N
              ≤ (Real.log 4 + 4) * (N : ℝ) * (2 * Real.log (N : ℝ)) := hmass_le
          _ = (Real.log 4 + 4) * (Real.sqrt N * Real.sqrt N) * (2 * Real.log (N : ℝ)) := by
                rw [Real.mul_self_sqrt hNpos.le]
          _ ≤ (Real.log 4 + 4) * (Real.sqrt N * (4 * (q.totient : ℝ))) * (2 * Real.log (N : ℝ)) := by
                gcongr
          _ = 2 * (4 * (Real.log 4 + 4)) * Real.sqrt N * Real.log (N : ℝ) * (q.totient : ℝ) := by
                ring
      rw [norm_neg, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_of_nonneg hmass_nn]
      calc
        (doublePrimeTailMass N / (q.totient : ℝ)) ^ 2
            ≤ (2 * (4 * (Real.log 4 + 4)) * Real.sqrt N * Real.log (N : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiv 2
        _ = 4 * C * Real.sqrt N ^ 2 * (Real.log (N : ℝ)) ^ 2 := by dsimp [C]; ring
        _ = 4 * C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt hNpos.le]
    dsimp only [Function.comp_apply] at hbd
    rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hbd
    have hlog_bd : 4 * C * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (5 / 12 + δ : ℝ) := by
      calc 4 * C * (Real.log (N : ℝ)) ^ 2
          ≤ 4 * C * ((1 / (4 * C)) * (N : ℝ) ^ (5 / 12 + δ : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (N : ℝ) ^ (5 / 12 + δ : ℝ) := by field_simp
    have hexp : Real.sqrt N * (N : ℝ) * (N : ℝ) ^ (5 / 12 + δ : ℝ) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    calc
      (∑ q ∈ band N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2)
          ≤ ∑ _q ∈ band N, (4 * C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := sum_le_sum hpt
      _ = ((band N).card : ℝ) * (4 * C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by simp
      _ ≤ Real.sqrt N * (4 * C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (by positivity)
      _ = Real.sqrt N * (N : ℝ) * (4 * C * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ Real.sqrt N * (N : ℝ) * (N : ℝ) ^ (5 / 12 + δ : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp
  have hnorm_sq_add : ∀ z w : ℂ, ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hnorm_sq_sub : ∀ z w : ℂ, ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  constructor
  · intro htail δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := htail (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hprinc_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ 32), ?_⟩
    intro N hN hN2 a ha
    have hN32 : 32 ≤ N := (le_trans (le_max_right K₃ 32) (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₃ N ((le_trans (le_max_left K₃ 32) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ lowBand N,
        ‖doublePrimeTailCharSum N q (a q)‖ ^ 2 ≤
          2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2 := by
      intro q hq
      have hqB : q ∈ band N := (mem_filter.mp hq).1
      have hp : Nat.Prime q := (mem_filter.mp hqB).2.1
      have hex := doublePrimeTail_eq_gauss_char_expansion hN32 hqB (ha q hp).2
      have hre : doublePrimeTailCharSum N q (a q) =
          doublePrimeTail N ((a q : ℝ) / q) -
            (-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))) := by
        linear_combination -hex
      rw [hre]
      exact hnorm_sq_sub _ _
    calc
      (∑ q ∈ lowBand N, ‖doublePrimeTailCharSum N q (a q)‖ ^ 2)
          ≤ ∑ q ∈ lowBand N, (2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) +
            2 * (∑ q ∈ lowBand N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
  · intro hchar δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := hchar (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hprinc_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ 32), ?_⟩
    intro N hN hN2 a ha
    have hN32 : 32 ≤ N := (le_trans (le_max_right K₃ 32) (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₃ N ((le_trans (le_max_left K₃ 32) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ lowBand N,
        ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 ≤
          2 * ‖doublePrimeTailCharSum N q (a q)‖ ^ 2 +
          2 * ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2 := by
      intro q hq
      have hqB : q ∈ band N := (mem_filter.mp hq).1
      have hp : Nat.Prime q := (mem_filter.mp hqB).2.1
      rw [doublePrimeTail_eq_gauss_char_expansion hN32 hqB (ha q hp).2]
      have h := hnorm_sq_add (-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ)))
        (doublePrimeTailCharSum N q (a q))
      linarith
    calc
      (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2)
          ≤ ∑ q ∈ lowBand N, (2 * ‖doublePrimeTailCharSum N q (a q)‖ ^ 2 +
              2 * ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ q ∈ lowBand N, ‖doublePrimeTailCharSum N q (a q)‖ ^ 2) +
            2 * (∑ q ∈ lowBand N, ‖-((doublePrimeTailMass N : ℂ) / (q.totient : ℂ))‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring

/-- Exact prime-outer summation swap for `doublePrimeTail N`: expresses `doublePrimeTail N α`
with primes `p ∈ (⌊N^(17/24)⌋, N/2]` on the outside and a pure geometric series
`∑_{2 ≤ k ≤ ⌊N/p⌋} phase (α * (k * p))` on the inside. -/
theorem doublePrimeTail_eq_prime_outer_sum (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    doublePrimeTail N α =
      ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) *
          ∑ k ∈ Ioc 1 (N / p), OAI.Problem337.RealPhase.phase (α * (k * p : ℕ)) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hV_gt : (N : ℝ) ^ (17 / 24 : ℝ) < ((cut17_24 N + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hK_bound : ∀ p : ℕ, cut17_24 N < p → N / p ≤ cut7_24 N := by
    intro p hp
    have hppos : 0 < p := by omega
    have hpr : (N : ℝ) ^ (17 / 24 : ℝ) < (p : ℝ) :=
      hV_gt.trans_le (by exact_mod_cast hp)
    have hdiv : (N / p : ℕ) < cut7_24 N + 1 := by
      have hdivR : ((N / p : ℕ) : ℝ) < (N : ℝ) ^ (7 / 24 : ℝ) := by
        have h1 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : (N : ℝ) / (p : ℝ) < (N : ℝ) ^ (7 / 24 : ℝ) := by
          rw [div_lt_iff₀ (Nat.cast_pos.2 hppos)]
          have hmul : (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          nlinarith [mul_lt_mul_of_pos_left hpr (Real.rpow_pos_of_pos hNpos (7 / 24 : ℝ))]
        exact h1.trans_lt h2
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (7 / 24 : ℝ))
      have : ((N / p : ℕ) : ℝ) < ((cut7_24 N + 1 : ℕ) : ℝ) := by
        dsimp only [cut7_24]; push_cast; linarith
      exact_mod_cast this
    omega
  unfold doublePrimeTail
  set P := (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime
  set K := Ioc 1 (cut7_24 N)
  have hlhs : (∑ k ∈ K, ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))) =
      ∑ k ∈ K, ∑ p ∈ P, if k * p ≤ N then
        (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ)) else 0 := by
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [P, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hpV, hpNk⟩, hpp⟩
      have hdiv2 : N / k ≤ N / 2 := Nat.div_le_div_left hk2 (by decide)
      have hmul : k * p ≤ N := by
        have := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mp hpNk
        linarith
      exact ⟨⟨⟨hpV, hpNk.trans hdiv2⟩, hpp⟩, hmul⟩
    · rintro ⟨⟨⟨hpV, _⟩, hpp⟩, hmul⟩
      have hpNk : p ≤ N / k := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr (by linarith)
      exact ⟨⟨hpV, hpNk⟩, hpp⟩
  have hrhs : (∑ p ∈ P, (Real.log (p : ℕ) : ℂ) *
        ∑ k ∈ Ioc 1 (N / p), OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))) =
      ∑ p ∈ P, ∑ k ∈ K, if k * p ≤ N then
        (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ)) else 0 := by
    refine sum_congr rfl fun p hp => ?_
    have hpV : cut17_24 N < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hppos : 0 < p := by omega
    rw [Finset.mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [K, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hk1, hkNp⟩
      have hmul : k * p ≤ N := (Nat.le_div_iff_mul_le hppos).mp hkNp
      exact ⟨⟨hk1, hkNp.trans (hK_bound p hpV)⟩, hmul⟩
    · rintro ⟨⟨hk1, _⟩, hmul⟩
      exact ⟨hk1, (Nat.le_div_iff_mul_le hppos).mpr hmul⟩
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Dual prime-frequency kernel attached to a modulus subset `Q` and complex weight vector `u`:
`F(p) = ∑_{q ∈ Q} u(q) ∑_{2 ≤ k ≤ ⌊N/p⌋} e(a(q) k p / q)`. -/
noncomputable def dualPrimeKernel (N : ℕ) (Q : Finset ℕ) (a : ℕ → ℕ) (u : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ q ∈ Q, u q * ∑ k ∈ Ioc 1 (N / p),
    OAI.Problem337.RealPhase.phase (((a q : ℝ) / q) * (k * p : ℕ))

/-- Exact `L^1` duality upper bound for `doublePrimeTail N`: bypassing `L^2` Cauchy-Schwarz
in `p` (which saturates at `N^2`), any uniform `L^1` bound `B` on `dualPrimeKernel` over unit
vectors `∑_{q ∈ Q} ‖u q‖^2 ≤ 1` yields `∑_{q ∈ Q} ‖doublePrimeTail N (a q / q)‖^2 ≤ (log N)^2 * B^2`. -/
theorem doublePrimeTail_l1_duality_bound {N : ℕ} (hN : 2 ≤ N) (Q : Finset ℕ) (a : ℕ → ℕ)
    {B : ℝ} (_hB : 0 ≤ B)
    (hdual : ∀ u : ℕ → ℂ, (∑ q ∈ Q, ‖u q‖ ^ 2) ≤ 1 →
      (∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
        ‖dualPrimeKernel N Q a u p‖) ≤ B) :
    (∑ q ∈ Q, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤ (Real.log N * B) ^ 2 := by
  set E : ℝ := ∑ q ∈ Q, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2
  have hE_nn : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hE0 : E = 0
  · rw [hE0]; exact sq_nonneg _
  have hEpos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
  have hsqpos : 0 < Real.sqrt E := Real.sqrt_pos.2 hEpos
  let u : ℕ → ℂ := fun q =>
    star (doublePrimeTail N ((a q : ℝ) / q)) / (Real.sqrt E : ℂ)
  have hu_norm : (∑ q ∈ Q, ‖u q‖ ^ 2) ≤ 1 := by
    have hterm : ∀ q ∈ Q, ‖u q‖ ^ 2 = ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 / E := by
      intro q _
      dsimp only [u]
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqpos,
        div_pow, Real.sq_sqrt hEpos.le]
    rw [sum_congr rfl hterm, ← Finset.sum_div, div_self hEpos.ne']
  have hinner : ((Real.sqrt E : ℝ) : ℂ) =
      ∑ q ∈ Q, u q * doublePrimeTail N ((a q : ℝ) / q) := by
    have hterm : ∀ q ∈ Q, u q * doublePrimeTail N ((a q : ℝ) / q) =
        ((‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 : ℝ) : ℂ) / (Real.sqrt E : ℂ) := by
      intro q _
      dsimp only [u]
      rw [div_mul_eq_mul_div, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    rw [sum_congr rfl hterm, ← Finset.sum_div]
    have hE_eq : (∑ q ∈ Q, ((‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 : ℝ) : ℂ)) = (E : ℂ) := by
      dsimp only [E]; push_cast; rfl
    rw [hE_eq]
    have hsqC : (Real.sqrt E : ℂ) ≠ 0 := by exact_mod_cast hsqpos.ne'
    have hEsq : (E : ℂ) = (Real.sqrt E : ℂ) * (Real.sqrt E : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hEpos.le).symm
    rw [hEsq, mul_div_cancel_right₀ _ hsqC]
  have hswap : (∑ q ∈ Q, u q * doublePrimeTail N ((a q : ℝ) / q)) =
      ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) * dualPrimeKernel N Q a u p := by
    have h1 : (∑ q ∈ Q, u q * doublePrimeTail N ((a q : ℝ) / q)) =
        ∑ q ∈ Q, ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
          u q * ((Real.log (p : ℕ) : ℂ) *
            ∑ k ∈ Ioc 1 (N / p), OAI.Problem337.RealPhase.phase (((a q : ℝ) / q) * (k * p : ℕ))) := by
      refine sum_congr rfl fun q _ => ?_
      rw [doublePrimeTail_eq_prime_outer_sum N hN, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    refine sum_congr rfl fun p _ => ?_
    unfold dualPrimeKernel
    rw [Finset.mul_sum]
    refine sum_congr rfl fun q _ => by ring
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsqrt_le : Real.sqrt E ≤ Real.log N * B := by
    calc
      Real.sqrt E = ‖((Real.sqrt E : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqpos]
      _ = ‖∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
            (Real.log (p : ℕ) : ℂ) * dualPrimeKernel N Q a u p‖ := by
            rw [hinner, hswap]
      _ ≤ ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
            ‖(Real.log (p : ℕ) : ℂ) * dualPrimeKernel N Q a u p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
            Real.log N * ‖dualPrimeKernel N Q a u p‖ := by
            refine sum_le_sum fun p hp => ?_
            have hp_prime : p.Prime := (mem_filter.mp hp).2
            have hp_le : p ≤ N := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.div_le_self N 2)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))]
            exact mul_le_mul_of_nonneg_right
              (Real.log_le_log (Nat.cast_pos.2 hp_prime.pos) (by exact_mod_cast hp_le))
              (norm_nonneg _)
      _ = Real.log N * ∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
            ‖dualPrimeKernel N Q a u p‖ := (Finset.mul_sum ..).symm
      _ ≤ Real.log N * B := mul_le_mul_of_nonneg_left (hdual u hu_norm) hlogN_nn
  have hsq := pow_le_pow_left₀ hsqpos.le hsqrt_le 2
  rwa [Real.sq_sqrt hEpos.le] at hsq

/-- `L^1`-duality sufficiency criterion wired directly to the frozen target: proving
`∑_{p ∈ (N^(17/24), N/2]} ‖dualPrimeKernel N (lowBand N) a u p‖ ≤ N^(23/24 + δ)`
for unit-norm `u` implies `Conjectures.Goldbach.WorstNumeratorQuadraticMean`. -/
theorem doublePrimeTail_l1_criterion_suffices
    (hL1 : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      ∀ u : ℕ → ℂ, (∑ q ∈ lowBand N, ‖u q‖ ^ 2) ≤ 1 →
        (∑ p ∈ (Ioc (cut17_24 N) (N / 2)).filter Nat.Prime,
          ‖dualPrimeKernel N (lowBand N) a u p‖) ≤ (N : ℝ) ^ ((23 : ℝ) / 24 + δ)) :
    let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η) := by
  rw [double_prime_tail_reduction_iff]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨K₁, hK₁⟩ := hL1 (δ / 4) hδ4
  have hlit := ((isLittleO_log_rpow_atTop hδ4).comp_tendsto
    tendsto_natCast_atTop_atTop).bound zero_lt_one
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hlit
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN hN2 a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 := doublePrimeTail_l1_duality_bound hN2 (lowBand N) a
    (Real.rpow_nonneg hNpos.le ((23 : ℝ) / 24 + δ / 4))
    (hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
  have h2 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN)
  dsimp only [Function.comp_apply] at h2
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h2
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hprod : Real.log (N : ℝ) * (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 4) ≤
      (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 2) := by
    calc Real.log (N : ℝ) * (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 4)
        ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 4) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
  calc
    (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2)
        ≤ (Real.log (N : ℝ) * (N : ℝ) ^ ((23 : ℝ) / 24 + δ / 4)) ^ 2 := h1
    _ ≤ ((N : ℝ) ^ ((23 : ℝ) / 24 + δ / 2)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hlog_nn (Real.rpow_nonneg hNpos.le _)) hprod 2
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
          rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; push_cast; ring

/-! ## Section 3: Direction C — Cutoff-Free Dilated Primes, Parametric Chebyshev Cancellation, and Well-Spaced Dyadic Resonance Elimination -/

/-- Prime exponential sum up to inclusive cutoff `X`:
`∑_{p ≤ X, p prime} (log p) * phase (α * p)`. -/
noncomputable def primeSumLe (X : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Ioc 0 X).filter Nat.Prime,
    (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (p : ℕ))

/-- Cutoff-free dilated prime sum over multipliers `2 ≤ k ≤ K`:
`∑_{2 ≤ k ≤ K} primeSumLe (N / k) (k * α)`. -/
noncomputable def dilatedPrimeSum (N K : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Ioc 1 K,
    ∑ p ∈ (Ioc 0 (N / k)).filter Nat.Prime,
      (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))

/-- Rectangular short-prime sum removed when passing from `dilatedPrimeSum` to `doublePrimeTail`. -/
noncomputable def shortPrimeRectangle (K V : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Ioc 1 K,
    ∑ p ∈ (Ioc 0 V).filter Nat.Prime,
      (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))

/-- Exact algebraic splitting separating `doublePrimeTail N` into the cutoff-free dilated prime
sum minus the rectangular short-prime sum. -/
theorem doublePrimeTail_eq_dilated_sub_rectangle (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    doublePrimeTail N α =
      dilatedPrimeSum N (cut7_24 N) α - shortPrimeRectangle (cut7_24 N) (cut17_24 N) α := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold doublePrimeTail dilatedPrimeSum shortPrimeRectangle
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkpos : 0 < k := by have := (mem_Ioc.mp hk).1; omega
  have hV_le : cut17_24 N ≤ N / k := by
    have hkR : (k : ℝ) ≤ (N : ℝ) ^ (7 / 24 : ℝ) :=
      (show (k : ℝ) ≤ (cut7_24 N : ℝ) by exact_mod_cast (mem_Ioc.mp hk).2).trans
        (Nat.floor_le (by positivity))
    have hVR : (cut17_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Nat.floor_le (by positivity)
    have hprodR : (k : ℝ) * (cut17_24 N : ℝ) ≤ (N : ℝ) := by
      calc (k : ℝ) * (cut17_24 N : ℝ)
          ≤ (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) :=
            mul_le_mul hkR hVR (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hprod : cut17_24 N * k ≤ N := by
      have : k * cut17_24 N ≤ N := by exact_mod_cast hprodR
      linarith
    exact (Nat.le_div_iff_mul_le hkpos).mpr hprod
  have hdisj : Disjoint ((Ioc 0 (cut17_24 N)).filter Nat.Prime)
      ((Ioc (cut17_24 N) (N / k)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_Ioc.mp (mem_filter.mp hp1).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
    omega
  have hunion : (Ioc 0 (N / k)).filter Nat.Prime =
      (Ioc 0 (cut17_24 N)).filter Nat.Prime ∪ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hNk⟩, hpp⟩
      by_cases hle : p ≤ cut17_24 N
      · exact Or.inl ⟨⟨h0, hle⟩, hpp⟩
      · exact Or.inr ⟨⟨by omega, hNk⟩, hpp⟩
    · rintro (⟨⟨h0, hle⟩, hpp⟩ | ⟨⟨hgt, hNk⟩, hpp⟩)
      · exact ⟨⟨h0, hle.trans hV_le⟩, hpp⟩
      · exact ⟨⟨by omega, hNk⟩, hpp⟩
  rw [hunion, sum_union hdisj, add_sub_cancel_left]

private lemma sum_inv_min_le_two_harmonic (q : ℕ) (hq : 2 ≤ q) :
    (∑ r ∈ Ico 1 q, (q : ℝ) / (2 * (min r (q - r) : ℕ))) ≤ (q : ℝ) * (harmonic q : ℝ) := by
  have hterm : ∀ r ∈ Ico 1 q,
      (q : ℝ) / (2 * (min r (q - r) : ℕ)) ≤
        (q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ) + (1 : ℝ) / ((q - r : ℕ) : ℝ)) := by
    intro r hr
    obtain ⟨hr1, hrq⟩ := mem_Ico.mp hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hqrpos : (0 : ℝ) < (q - r : ℕ) := by exact_mod_cast (show 0 < q - r by omega)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rcases le_total r (q - r) with hle | hle
    · rw [Nat.min_eq_left hle]
      have hnn : (0 : ℝ) ≤ (q : ℝ) / 2 * ((1 : ℝ) / ((q - r : ℕ) : ℝ)) := by positivity
      calc (q : ℝ) / (2 * (r : ℝ)) = (q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ)) := by ring
        _ ≤ (q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ)) + (q : ℝ) / 2 * ((1 : ℝ) / ((q - r : ℕ) : ℝ)) := by
            linarith
        _ = _ := by ring
    · rw [Nat.min_eq_right hle]
      have hnn : (0 : ℝ) ≤ (q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ)) := by positivity
      calc (q : ℝ) / (2 * ((q - r : ℕ) : ℝ)) = (q : ℝ) / 2 * ((1 : ℝ) / ((q - r : ℕ) : ℝ)) := by ring
        _ ≤ (q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ)) + (q : ℝ) / 2 * ((1 : ℝ) / ((q - r : ℕ) : ℝ)) := by
            linarith
        _ = _ := by ring
  have hrev : (∑ r ∈ Ico 1 q, (1 : ℝ) / ((q - r : ℕ) : ℝ)) =
      ∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) := by
    refine sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨h1, h2⟩ := mem_Ico.mp hr
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (mem_Ico.mp hr₁).2
      have h2 := (mem_Ico.mp hr₂).2
      omega
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_Ico.mp hs
      exact ⟨q - s, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hharm : (∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ)) ≤ (harmonic q : ℝ) := by
    have heq : (harmonic q : ℝ) = ∑ r ∈ Icc 1 q, ((r : ℝ)⁻¹) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [heq]
    have hsub : Ico 1 q ⊆ Icc 1 q := fun r hr =>
      mem_Icc.mpr ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.le⟩
    have hconv : (∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ)) = ∑ r ∈ Ico 1 q, (r : ℝ)⁻¹ :=
      sum_congr rfl fun r _ => one_div (r : ℝ)
    rw [hconv]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  calc
    (∑ r ∈ Ico 1 q, (q : ℝ) / (2 * (min r (q - r) : ℕ)))
        ≤ ∑ r ∈ Ico 1 q, ((q : ℝ) / 2 * ((1 : ℝ) / (r : ℝ) + (1 : ℝ) / ((q - r : ℕ) : ℝ))) :=
          sum_le_sum hterm
    _ = (q : ℝ) / 2 * ((∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ)) +
          ∑ r ∈ Ico 1 q, (1 : ℝ) / ((q - r : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, sum_add_distrib]
    _ = (q : ℝ) * ∑ r ∈ Ico 1 q, (1 : ℝ) / (r : ℝ) := by rw [hrev]; ring
    _ ≤ (q : ℝ) * (harmonic q : ℝ) := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg q)

private lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact sum_nonneg fun _ _ => by positivity

private lemma min_residue_div_le_integerDistance {q r : ℕ} (hq : 0 < q) (hr : r < q) (m : ℤ) :
    ((min r (q - r) : ℕ) : ℝ) / (q : ℝ) ≤ integerDistance ((m : ℝ) + (r : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  set k : ℤ := round ((m : ℝ) + (r : ℝ) / (q : ℝ))
  unfold integerDistance
  change ((min r (q - r) : ℕ) : ℝ) / (q : ℝ) ≤ |(m : ℝ) + (r : ℝ) / (q : ℝ) - (k : ℝ)|
  set d : ℤ := m - k
  have hrew : (m : ℝ) + (r : ℝ) / (q : ℝ) - (k : ℝ) = ((d : ℝ) * (q : ℝ) + (r : ℝ)) / (q : ℝ) := by
    dsimp [d]; push_cast; field_simp; ring
  rw [hrew, abs_div, abs_of_pos hqpos]
  refine div_le_div_of_nonneg_right ?_ hqpos.le
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · rcases eq_or_ne d (-1) with hd | hne1
    · rw [hd]
      have hsub : ((-1 : ℤ) : ℝ) * (q : ℝ) + (r : ℝ) = -((q - r : ℕ) : ℝ) := by
        have hqR : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
        push_cast; linarith
      rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.min_le_right r (q - r)
    · have hd2 : d ≤ -2 := by omega
      have hdR : (d : ℝ) ≤ -2 := by exact_mod_cast hd2
      have hmin_le : ((min r (q - r) : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Nat.min_le_left r (q - r)).trans hr.le
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.le
      have hnegval : (d : ℝ) * (q : ℝ) + (r : ℝ) ≤ -(q : ℝ) := by nlinarith
      have habs : (q : ℝ) ≤ |(d : ℝ) * (q : ℝ) + (r : ℝ)| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact hmin_le.trans habs
  · rw [hzero, Int.cast_zero, zero_mul, zero_add, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.min_le_left r (q - r)
  · have hd1 : 1 ≤ d := by omega
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hmin_le : ((min r (q - r) : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.min_le_left r (q - r)).trans hr.le
    have hposval : (q : ℝ) ≤ (d : ℝ) * (q : ℝ) + (r : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [abs_of_nonneg (by linarith)]
    exact hmin_le.trans hposval

private lemma norm_dilated_geom_le {K q b p : ℕ} (hq : q.Prime) (hb : b.Coprime q)
    (hpp : p.Prime) (hneq : p ≠ q) :
    ‖∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ ≤
      (q : ℝ) / (2 * (min (Nat.mod (p * b) q) (q - Nat.mod (p * b) q) : ℕ)) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq.pos
  have hnd : ¬ q ∣ p := by
    intro hd
    rcases hpp.eq_one_or_self_of_dvd q hd with h1 | heq
    · exact hq.ne_one h1
    · exact hneq heq.symm
  have hcop_pb : Nat.Coprime (p * b) q :=
    Nat.Coprime.mul_left (hq.coprime_iff_not_dvd.mpr hnd).symm hb
  set r : ℕ := Nat.mod (p * b) q
  have hr_lt : r < q := Nat.mod_lt _ hq.pos
  have hr_pos : 0 < r := by
    by_contra! h0
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h0
    have hd : q ∣ p * b := Nat.dvd_of_mod_eq_zero hr0
    exact hq.ne_one ((Nat.gcd_eq_right hd).symm.trans hcop_pb)
  have hval : ((b : ℝ) / q) * (p : ℝ) = ((((p * b) / q : ℕ) : ℤ) : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hdiv : q * ((p * b) / q) + r = p * b := Nat.div_add_mod (p * b) q
    have hR : (q : ℝ) * (((p * b) / q : ℕ) : ℝ) + (r : ℝ) = (p : ℝ) * (b : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_natCast]
    field_simp
    linarith
  have hdist : ((min r (q - r) : ℕ) : ℝ) / (q : ℝ) ≤
      integerDistance (((b : ℝ) / q) * (p : ℝ)) := by
    rw [hval]
    exact min_residue_div_le_integerDistance hq.pos hr_lt ((p * b) / q : ℕ)
  have hmin_pos : (0 : ℝ) < (min r (q - r) : ℕ) := by
    have : 0 < min r (q - r) := Nat.lt_min.mpr ⟨hr_pos, by omega⟩
    exact_mod_cast this
  have hdist_pos : 0 < integerDistance (((b : ℝ) / q) * (p : ℝ)) :=
    lt_of_lt_of_le (div_pos hmin_pos hqpos) hdist
  rcases le_or_gt K 1 with hK1 | hK1
  · have hempty : Ioc 1 K = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, sum_empty, norm_zero]
    positivity
  · have hbij : (∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))) =
        ∑ j ∈ range (K - 1), OAI.Problem337.RealPhase.phase
          ((((b : ℝ) / q) * (p : ℝ)) * (2 + (j : ℝ)) + 0) := by
      refine sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
        exact mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (mem_Ioc.mp hk₁).1
        have h2 := (mem_Ioc.mp hk₂).1
        omega
      · intro j hj
        have hj' := mem_range.mp hj
        exact ⟨j + 2, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
        congr 1
        have hcast : (2 : ℝ) + ((k - 2 : ℕ) : ℝ) = (k : ℝ) := by
          have : 2 + (k - 2) = k := by omega
          exact_mod_cast this
        rw [hcast]; push_cast; ring
    rw [hbij]
    have henv := OAI.Problem337.RealPhase.norm_sum_shift_phase_le_envelope
      (((b : ℝ) / q) * (p : ℝ)) 0 2 (K - 1)
    unfold OAI.Problem337.RealPhase.envelope at henv
    rw [ite_eq_right hdist_pos.ne'] at henv
    calc
      _ ≤ 1 / (2 * integerDistance (((b : ℝ) / q) * (p : ℝ))) := henv.trans (min_le_right _ _)
      _ ≤ 1 / (2 * (((min r (q - r) : ℕ) : ℝ) / (q : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (q : ℝ) / (2 * (min r (q - r) : ℕ)) := by field_simp

/-- Elementary pointwise bound on the rectangular short-prime sum `shortPrimeRectangle K V`
at any reduced fraction `b / q` with `q` prime: bounded by `(K + (V + q) * H_q) * log N`,
requiring no large sieve and no divisor bound. -/
theorem shortPrimeRectangle_pointwise_bound {N V q b : ℕ} (K : ℕ) (hN : 2 ≤ N)
    (hVN : V ≤ N) (hq : q.Prime) (hb : b.Coprime q) :
    ‖shortPrimeRectangle K V ((b : ℝ) / q)‖ ≤
      ((K : ℝ) + ((V : ℝ) + (q : ℝ)) * (harmonic q : ℝ)) * Real.log N := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq.pos
  unfold shortPrimeRectangle
  rw [Finset.sum_comm]
  have hpull : (∑ p ∈ (Ioc 0 V).filter Nat.Prime,
        ∑ k ∈ Ioc 1 K, (Real.log (p : ℕ) : ℂ) *
          OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))) =
      ∑ p ∈ (Ioc 0 V).filter Nat.Prime, (Real.log (p : ℕ) : ℂ) *
        ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ)) :=
    sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
  rw [hpull]
  set P := (Ioc 0 V).filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not P (fun p => p = q)]
  have hqterm : ‖∑ p ∈ P.filter (fun p => p = q), (Real.log (p : ℕ) : ℂ) *
        ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ ≤
      (K : ℝ) * Real.log N := by
    have hcard_le : (P.filter (fun p => p = q)).card ≤ 1 := by
      have hsub : P.filter (fun p => p = q) ⊆ {q} := fun p hp =>
        mem_singleton.mpr (mem_filter.mp hp).2
      exact (card_le_card hsub).trans_eq (card_singleton q)
    calc
      _ ≤ ∑ p ∈ P.filter (fun p => p = q),
            ‖(Real.log (p : ℕ) : ℂ) *
              ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ P.filter (fun p => p = q), (K : ℝ) * Real.log N := by
          refine sum_le_sum fun p hp => ?_
          have hpP : p ∈ P := (mem_filter.mp hp).1
          have hpp : p.Prime := (mem_filter.mp hpP).2
          have hpN : p ≤ N := (mem_Ioc.mp (mem_filter.mp hpP).1).2.trans hVN
          have hlogp : ‖(Real.log (p : ℕ) : ℂ)‖ ≤ Real.log N := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le))]
            exact Real.log_le_log (Nat.cast_pos.2 hpp.pos) (by exact_mod_cast hpN)
          have hinner : ‖∑ k ∈ Ioc 1 K,
              OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ ≤ (K : ℝ) := by
            calc
              _ ≤ ∑ _k ∈ Ioc 1 K, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun k _ => by
                    rw [OAI.Problem337.RealPhase.norm_phase])
              _ = ((Ioc 1 K).card : ℝ) := by simp
              _ ≤ (K : ℝ) := by
                    have : (Ioc 1 K).card ≤ K := by simp
                    exact_mod_cast this
          rw [norm_mul]
          calc ‖(Real.log (p : ℕ) : ℂ)‖ * _ ≤ Real.log N * (K : ℝ) :=
                mul_le_mul hlogp hinner (norm_nonneg _) hlogN_nn
            _ = (K : ℝ) * Real.log N := by ring
      _ = ((P.filter (fun p => p = q)).card : ℝ) * ((K : ℝ) * Real.log N) := by simp
      _ ≤ 1 * ((K : ℝ) * Real.log N) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = (K : ℝ) * Real.log N := one_mul _
  set P' := P.filter (fun p => ¬ p = q)
  have hfiber : ∀ r ∈ Ico 1 q,
      ((P'.filter (fun p => Nat.mod (p * b) q = r)).card : ℝ) ≤ (V : ℝ) / (q : ℝ) + 1 := by
    intro r _
    have hinj : Set.InjOn (fun p => p / q)
        ((P'.filter (fun p => Nat.mod (p * b) q = r)) : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      have hr₁ : Nat.mod (p₁ * b) q = r := (mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have hr₂ : Nat.mod (p₂ * b) q = r := (mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      have hmodeq : p₁ * b ≡ p₂ * b [MOD q] := hr₁.trans hr₂.symm
      have hmod : Nat.mod p₁ q = Nat.mod p₂ q := Nat.ModEq.cancel_right_of_coprime hb.symm hmodeq
      have h1 : q * (p₁ / q) + Nat.mod p₁ q = p₁ := Nat.div_add_mod p₁ q
      have h2 : q * (p₂ / q) + Nat.mod p₂ q = p₂ := Nat.div_add_mod p₂ q
      dsimp only at hdiv
      rw [hdiv, hmod] at h1
      exact h1.symm.trans h2
    have hmaps : Set.MapsTo (fun p => p / q)
        ((P'.filter (fun p => Nat.mod (p * b) q = r)) : Set ℕ) (range (V / q + 1) : Set ℕ) := by
      intro p hp
      have hpP : p ∈ P := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hp)).1).1
      have hpV : p ≤ V := (mem_Ioc.mp (mem_filter.mp hpP).1).2
      exact Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpV)))
    have hcardN : (P'.filter (fun p => Nat.mod (p * b) q = r)).card ≤ V / q + 1 := by
      have hc := Finset.card_le_card_of_injOn (fun p => p / q) hmaps hinj
      rwa [card_range] at hc
    have hcast : ((P'.filter (fun p => Nat.mod (p * b) q = r)).card : ℝ) ≤ ((V / q : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcardN
    have hdiv_le : ((V / q : ℕ) : ℝ) ≤ (V : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self V q
    linarith
  have hmaps_r : ∀ p ∈ P', Nat.mod (p * b) q ∈ Ico 1 q := by
    intro p hp'
    have hpP : p ∈ P := (mem_filter.mp hp').1
    have hpp : p.Prime := (mem_filter.mp hpP).2
    have hneq : p ≠ q := (mem_filter.mp hp').2
    have hnd : ¬ q ∣ p := by
      intro hd
      rcases hpp.eq_one_or_self_of_dvd q hd with h1 | heq
      · exact hq.ne_one h1
      · exact hneq heq.symm
    have hcop_pb : Nat.Coprime (p * b) q :=
      Nat.Coprime.mul_left (hq.coprime_iff_not_dvd.mpr hnd).symm hb
    have hpos : 0 < Nat.mod (p * b) q := by
      by_contra! h0
      have hd : q ∣ p * b := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h0)
      exact hq.ne_one ((Nat.gcd_eq_right hd).symm.trans hcop_pb)
    exact mem_Ico.mpr ⟨hpos, Nat.mod_lt _ hq.pos⟩
  have hrest : ‖∑ p ∈ P', (Real.log (p : ℕ) : ℂ) *
        ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ ≤
      ((V : ℝ) + (q : ℝ)) * (harmonic q : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ p ∈ P', ‖(Real.log (p : ℕ) : ℂ) *
            ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ P', Real.log N *
            ((q : ℝ) / (2 * (min (Nat.mod (p * b) q) (q - Nat.mod (p * b) q) : ℕ))) := by
          refine sum_le_sum fun p hp' => ?_
          have hpP : p ∈ P := (mem_filter.mp hp').1
          have hpp : p.Prime := (mem_filter.mp hpP).2
          have hpN : p ≤ N := (mem_Ioc.mp (mem_filter.mp hpP).1).2.trans hVN
          have hlogp : ‖(Real.log (p : ℕ) : ℂ)‖ ≤ Real.log N := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le))]
            exact Real.log_le_log (Nat.cast_pos.2 hpp.pos) (by exact_mod_cast hpN)
          rw [norm_mul]
          exact mul_le_mul hlogp (norm_dilated_geom_le hq hb hpp (mem_filter.mp hp').2)
            (norm_nonneg _) hlogN_nn
      _ = Real.log N * ∑ p ∈ P',
            (q : ℝ) / (2 * (min (Nat.mod (p * b) q) (q - Nat.mod (p * b) q) : ℕ)) :=
          (Finset.mul_sum ..).symm
      _ = Real.log N * ∑ r ∈ Ico 1 q,
            ∑ _p ∈ P'.filter (fun p => Nat.mod (p * b) q = r),
              (q : ℝ) / (2 * (min r (q - r) : ℕ)) := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_r]
          refine sum_congr rfl fun r _ => sum_congr rfl fun p hp => ?_
          rw [(mem_filter.mp hp).2]
      _ ≤ Real.log N * ∑ r ∈ Ico 1 q,
            ((V : ℝ) / (q : ℝ) + 1) * ((q : ℝ) / (2 * (min r (q - r) : ℕ))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) hlogN_nn
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hfiber r hr) (by positivity)
      _ = Real.log N * (((V : ℝ) / (q : ℝ) + 1) *
            ∑ r ∈ Ico 1 q, (q : ℝ) / (2 * (min r (q - r) : ℕ))) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.log N * (((V : ℝ) / (q : ℝ) + 1) * ((q : ℝ) * (harmonic q : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_inv_min_le_two_harmonic q hq.two_le) (by positivity))
            hlogN_nn
      _ = ((V : ℝ) + (q : ℝ)) * (harmonic q : ℝ) * Real.log N := by
          field_simp [hqpos.ne']
  have htri := (norm_add_le
    (∑ p ∈ P.filter (fun p => p = q), (Real.log (p : ℕ) : ℂ) *
      ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ)))
    (∑ p ∈ P', (Real.log (p : ℕ) : ℂ) *
      ∑ k ∈ Ioc 1 K, OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ)))).trans
    (add_le_add hqterm hrest)
  linarith

/-- Exact lossless equivalence removing the lower prime cutoff `p > ⌊N^(17/24)⌋₊` entirely:
the frozen target is equivalent to the `N^(23/12 + δ)` quadratic-mean bound for the cutoff-free
dilated prime sum `dilatedPrimeSum N ⌊N^(7/24)⌋₊` over `lowBand N`. -/
theorem dilatedPrimeSum_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N, ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  rw [double_prime_tail_reduction_iff]
  have hrect_ev : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N, ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    intro δ hδ
    have hlit := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hδ).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / 25 by norm_num)
    have hlog1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlit.and hlog1)
    refine ⟨max K 2, ?_⟩
    intro N hN hN2 a ha
    obtain ⟨hbd, hlogN1⟩ := hK N ((le_max_left K 2).trans hN)
    change 1 ≤ Real.log (N : ℝ) at hlogN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hVN : cut17_24 N ≤ N := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (17 / 24 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    have hpt : ∀ q ∈ band N,
        ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 ≤
          25 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by
      intro q hq
      obtain ⟨hp, hqN, hqsqrt, _⟩ := band_mem_bounds hN2 hq
      have hraw := shortPrimeRectangle_pointwise_bound (cut7_24 N) hN2 hVN hp (ha q hp).2
      have hK_le : (cut7_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      have hV_le : (cut17_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Nat.floor_le (by positivity)
      have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) :=
        hqsqrt.trans (by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      have hhq_le : (harmonic q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have h1 := harmonic_le_one_add_log q
        have h2 : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (Nat.cast_pos.2 hp.pos) (by exact_mod_cast hqN)
        linarith
      have hfac : (cut7_24 N : ℝ) + ((cut17_24 N : ℝ) + (q : ℝ)) * (harmonic q : ℝ) ≤
          5 * Real.log (N : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) := by
        have hsum : (cut17_24 N : ℝ) + (q : ℝ) ≤ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by linarith
        have hmul : ((cut17_24 N : ℝ) + (q : ℝ)) * (harmonic q : ℝ) ≤
            (2 * (N : ℝ) ^ (17 / 24 : ℝ)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul hsum hhq_le (harmonic_cast_nonneg q) (by positivity)
        have hKlog : (cut7_24 N : ℝ) ≤ Real.log (N : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) := by
          calc (cut7_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := hK_le
            _ = 1 * (N : ℝ) ^ (17 / 24 : ℝ) := (one_mul _).symm
            _ ≤ Real.log (N : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) :=
                mul_le_mul_of_nonneg_right hlogN1 (by positivity)
        linarith
      have hnorm_le : ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ≤
          5 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
        calc _ ≤ ((cut7_24 N : ℝ) + ((cut17_24 N : ℝ) + (q : ℝ)) * (harmonic q : ℝ)) * Real.log N := hraw
          _ ≤ (5 * Real.log (N : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ)) * Real.log N :=
              mul_le_mul_of_nonneg_right hfac (by linarith)
          _ = 5 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by ring
      calc
        _ ≤ (5 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = 25 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by ring
    dsimp only [Function.comp_apply] at hbd
    rw [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hbd
    have hlog_bd : 25 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ δ := by
      calc 25 * (Real.log (N : ℝ)) ^ 4 ≤ 25 * ((1 / 25 : ℝ) * (N : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ = (N : ℝ) ^ δ := by ring
    have hexp : Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ δ =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le,
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    calc
      (∑ q ∈ band N, ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2)
          ≤ ∑ _q ∈ band N, (25 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) :=
            sum_le_sum hpt
      _ = ((band N).card : ℝ) * (25 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) := by simp
      _ ≤ Real.sqrt N * (25 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (by positivity)
      _ = Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (25 * (Real.log (N : ℝ)) ^ 4) := by ring
      _ ≤ Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp
  have hnorm_sq_add : ∀ z w : ℂ, ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hnorm_sq_sub : ∀ z w : ℂ, ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  constructor
  · intro htail δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := htail (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hrect_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ 2), ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N,
        ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₃ N ((le_trans (le_max_left K₃ 2) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ lowBand N,
        ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2 ≤
          2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 := by
      intro q _
      have heq : dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q) =
          doublePrimeTail N ((a q : ℝ) / q) +
            shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q) := by
        linear_combination -(doublePrimeTail_eq_dilated_sub_rectangle N (by omega) ((a q : ℝ) / q))
      rw [heq]
      exact hnorm_sq_add _ _
    calc
      (∑ q ∈ lowBand N, ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2)
          ≤ ∑ q ∈ lowBand N, (2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) :=
            sum_le_sum hpt
      _ = 2 * (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) +
            2 * (∑ q ∈ lowBand N,
              ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
  · intro hdil δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := hdil (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := hrect_ev (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) (max K₃ 2), ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N,
        ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
      hK₃ N ((le_trans (le_max_left K₃ 2) (le_max_right _ _)).trans hN)
    have hpt : ∀ q ∈ lowBand N,
        ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 ≤
          2 * ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 := by
      intro q _
      rw [doublePrimeTail_eq_dilated_sub_rectangle N (by omega) ((a q : ℝ) / q)]
      exact hnorm_sq_sub _ _
    calc
      (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2)
          ≤ ∑ q ∈ lowBand N, (2 * ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) :=
            sum_le_sum hpt
      _ = 2 * (∑ q ∈ lowBand N, ‖dilatedPrimeSum N (cut7_24 N) ((a q : ℝ) / q)‖ ^ 2) +
            2 * (∑ q ∈ lowBand N,
              ‖shortPrimeRectangle (cut7_24 N) (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring

private lemma sum_inv_sqrt_Ioc_le_aux (K : ℕ) :
    (∑ k ∈ Ioc 0 K, (1 : ℝ) / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by
      ext k; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
      have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by nlinarith
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm1)]
      nlinarith
    linarith

/-- Parametric Dilated-Prime Cancellation Identity: for EVERY cutoff `1 ≤ K ≤ N`, every
`q ∈ band N`, and every reduced `b`, the sum `S(N, b/q) + ∑_{2 ≤ k ≤ K} primeSumLe (N/k) (k b / q)`
cancels pointwise to `O((typeIILogScale N)^2 * (N / K + sqrt (N * K) + sqrt N))`.
Specializing to `K = ⌊N^(1/3)⌋₊` improves the pointwise error from `N^(17/24)` down to
`N^(2/3)` (saving `N^(1/24)` pointwise and `N^(1/12)` in quadratic mean over `band N`). -/
theorem parametric_dilated_prime_cancellation {N K q b : ℕ} (hN : 2 ≤ N)
    (hK1 : 1 ≤ K) (hKN : K ≤ N) (hq : q ∈ band N) (hb : b.Coprime q) :
    ‖mangoldtSum N ((b : ℝ) / q) + dilatedPrimeSum N K ((b : ℝ) / q)‖ ≤
      120 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 *
        ((N : ℝ) / (K : ℝ) + Real.sqrt ((N : ℝ) * (K : ℝ)) + Real.sqrt N) := by
  classical
  open OAI.Problem337.Vaughan in
  set V : ℕ := N / K
  have hKpos : 0 < K := by omega
  have hKposR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hVN : V ≤ N := Nat.div_le_self N K
  have hVR : (V : ℝ) ≤ (N : ℝ) / (K : ℝ) := Nat.cast_div_le
  obtain ⟨hprime, hqN, hqmax, hdiv⟩ := band_mem_bounds hN hq
  set t : ℝ := (b : ℝ) / q
  set W : ℕ → ℂ := phaseAt t
  set L : ℝ := typeIILogScale N
  have hL : 1 ≤ L := one_le_typeIILogScale N
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hlogL : Real.log (N : ℝ) ≤ L := log_nat_le_typeIILogScale N N le_rfl
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hht : |t - ((b : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simp [t]
  have h1 := OAI.Problem337.VaughanHyperbolic.first_typeI_normalized_bound
    t (b : ℤ) q hprime.pos hb.isCoprime hht N 1 (by omega) hqN
  have h2 := OAI.Problem337.VaughanHyperbolic.second_typeI_normalized_bound
    t (b : ℤ) q hprime.pos hb.isCoprime hht N 1 V (by omega) hqN
  have h1_le : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
  have hv : ‖weightedSum (Ioc 0 N) W (shortPart V ArithmeticFunction.vonMangoldt)‖ ≤ (V : ℝ) * L ^ 2 := by
    apply (norm_short_vonMangoldt_sum_le N V W (fun k _ => by rw [norm_phaseAt])).trans
    exact mul_le_mul le_rfl ((log_nat_le_typeIILogScale N V hVN).trans hLsq)
      (Real.log_natCast_nonneg _) (Nat.cast_nonneg V)
  have hsplit_vaugh : weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
      weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V) =
      weightedSum (Ioc 0 N) W (shortPart V ArithmeticFunction.vonMangoldt) +
        weightedSum (Ioc 0 N) W (shortPart 1 (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) -
        weightedSum (Ioc 0 N) W (typeICoefficient 1 V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    rw [weighted_identity _ _ 1 V]
    unfold vaughanTypeIIWeight
    ring
  have htypeI : ‖mangoldtSum N t - weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V)‖ ≤
      98 * L ^ 2 * ((N : ℝ) / (K : ℝ) + Real.sqrt N) := by
    have hA := mangoldtSum_sub_weightedSum_norm N t
    have hlog_bd : Real.log (N : ℝ) ≤ L ^ 2 * Real.sqrt N := by
      calc Real.log (N : ℝ) ≤ L ^ 2 := hlogL.trans hLsq
        _ = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * Real.sqrt N := mul_le_mul_of_nonneg_left h1_le (sq_nonneg _)
    have he1 : (N : ℝ) / q + (1 : ℕ) + q ≤ 4 * Real.sqrt N := by push_cast; linarith
    have he2 : (N : ℝ) / q + ((1 : ℕ) : ℝ) * (V : ℝ) + q ≤ (N : ℝ) / (K : ℝ) + 3 * Real.sqrt N := by
      push_cast; linarith
    have hB : ‖weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
        weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V)‖ ≤
        (V : ℝ) * L ^ 2 + 16 * L ^ 2 * (4 * Real.sqrt N) +
          8 * L ^ 2 * ((N : ℝ) / (K : ℝ) + 3 * Real.sqrt N) := by
      rw [hsplit_vaugh]
      have ha' := h1.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
      have hc' := h2.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv ha')) hc')
    have htri : mangoldtSum N t - weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V) =
        (mangoldtSum N t - weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt) +
        (weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
          weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V)) := by ring
    rw [htri]
    have hcomb := (norm_add_le _ _).trans (add_le_add hA hB)
    nlinarith [sq_nonneg L]
  have hgt_div : ∀ k : ℕ, K < k → N / k ≤ V := by
    intro k hk
    have hk1 : K + 1 ≤ k := hk
    have hmul : N < k * (V + 1) := by
      have h1' : N < K * (V + 1) := by
        have hdm := Nat.div_add_mod N K
        have hml := Nat.mod_lt N hKpos
        dsimp [V]; nlinarith
      exact h1'.trans_le (Nat.mul_le_mul_right (V + 1) hk.le)
    have hlt : N / k < V + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
    omega
  have hprime_id : weightedSum (Ioc 0 N) W (vaughanTypeIIPrime 1 V) =
      -(dilatedPrimeSum N K t - shortPrimeRectangle K V t) := by
    unfold vaughanTypeIIPrime dilatedPrimeSum shortPrimeRectangle
    rw [weightedSum_mul, ← sum_sub_distrib, ← sum_neg_distrib]
    have hsub : Ioc 1 K ⊆ Ioc 0 N := fun k hk =>
      mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2.trans hKN⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
      rw [typeIICoefficient_one_eq_neg_one hk2, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      apply congrArg Neg.neg
      have hVle : V ≤ N / k := Nat.div_le_div_left (mem_Ioc.mp hk).2 (by omega)
      have hdisj : Disjoint ((Ioc 0 V).filter Nat.Prime) ((Ioc V (N / k)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have a1 := (mem_Ioc.mp (mem_filter.mp hp1).1).2
        have a2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
        omega
      have hunion : (Ioc 0 (N / k)).filter Nat.Prime =
          (Ioc 0 V).filter Nat.Prime ∪ (Ioc V (N / k)).filter Nat.Prime := by
        ext p
        simp only [mem_union, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨h0, hNk⟩, hpp⟩
          by_cases hle : p ≤ V
          · exact Or.inl ⟨⟨h0, hle⟩, hpp⟩
          · exact Or.inr ⟨⟨by omega, hNk⟩, hpp⟩
        · rintro (⟨⟨h0, hle⟩, hpp⟩ | ⟨⟨hgt, hNk⟩, hpp⟩)
          · exact ⟨⟨h0, hle.trans hVle⟩, hpp⟩
          · exact ⟨⟨lt_of_le_of_lt (Nat.zero_le V) hgt, hNk⟩, hpp⟩
      rw [hunion, sum_union hdisj, add_sub_cancel_left]
      have hpsub : (Ioc V (N / k)).filter Nat.Prime ⊆ Ioc 0 (N / k) := fun p hp =>
        mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le V) (mem_Ioc.mp (mem_filter.mp hp).1).1,
          (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
      rw [← sum_subset hpsub]
      · refine sum_congr rfl fun p hp => ?_
        obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
        have hpV : V < p := (mem_Ioc.mp hpI).1
        simp only [longPart, primeLambda, ArithmeticFunction.coe_mk, hpV, hpp, ite_true,
          ArithmeticFunction.vonMangoldt_apply_prime hpp, W, phaseAt, Nat.cast_mul]
      · intro p hp hnot
        by_cases hcond : V < p ∧ p.Prime
        · exact absurd (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcond.1, (mem_Ioc.mp hp).2⟩, hcond.2⟩) hnot
        · unfold longPart primeLambda
          simp only [ArithmeticFunction.coe_mk]
          by_cases hv' : V < p
          · have hnp : ¬ p.Prime := fun h => hcond ⟨hv', h⟩
            simp [hv', hnp]
          · simp [hv']
    · intro k hk hnot
      by_cases hk1 : k ≤ 1
      · rw [typeIICoefficient_eq_zero 1 k hk1, Complex.ofReal_zero, zero_mul]
      · have hkgt : K < k := by
          by_contra! hle
          exact hnot (mem_Ioc.mpr ⟨by omega, hle⟩)
        have hzero : (∑ p ∈ Ioc 0 (N / k), (longPart V primeLambda p : ℂ) * W (k * p)) = 0 :=
          sum_eq_zero fun p hp => by
            simp [longPart, not_lt.mpr ((mem_Ioc.mp hp).2.trans (hgt_div k hkgt))]
        rw [hzero, mul_zero]
  have hpow_bd : ‖weightedSum (Ioc 0 N) W (vaughanTypeIIPower 1 V)‖ ≤
      4 * Real.sqrt ((N : ℝ) * (K : ℝ)) * Real.log N := by
    unfold vaughanTypeIIPower
    rw [weightedSum_mul]
    have hsub : Ioc 1 K ⊆ Ioc 0 N := fun k hk =>
      mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2.trans hKN⟩
    have htrunc : (∑ k ∈ Ioc 0 N, (typeIICoefficient 1 k : ℂ) *
          ∑ m ∈ Ioc 0 (N / k), (longPart V powerLambda m : ℂ) * W (k * m)) =
        ∑ k ∈ Ioc 1 K, (typeIICoefficient 1 k : ℂ) *
          ∑ m ∈ Ioc 0 (N / k), (longPart V powerLambda m : ℂ) * W (k * m) := by
      symm
      apply sum_subset hsub
      intro k hk hnot
      by_cases hk1 : k ≤ 1
      · rw [typeIICoefficient_eq_zero 1 k hk1, Complex.ofReal_zero, zero_mul]
      · have hkgt : K < k := by
          by_contra! hle
          exact hnot (mem_Ioc.mpr ⟨by omega, hle⟩)
        have hzero : (∑ m ∈ Ioc 0 (N / k), (longPart V powerLambda m : ℂ) * W (k * m)) = 0 :=
          sum_eq_zero fun m hm => by
            simp [longPart, not_lt.mpr ((mem_Ioc.mp hm).2.trans (hgt_div k hkgt))]
        rw [hzero, mul_zero]
    rw [htrunc]
    have hinner : ∀ k ∈ Ioc 1 K,
        ‖(typeIICoefficient 1 k : ℂ) *
          ∑ m ∈ Ioc 0 (N / k), (longPart V powerLambda m : ℂ) * W (k * m)‖ ≤
        2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
      rw [typeIICoefficient_one_eq_neg_one hk2, norm_mul]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, norm_neg, norm_one, one_mul]
      rcases eq_or_ne (N / k) 0 with h0 | hnkpos
      · rw [h0]; simp; positivity
      have hnk1 : 1 ≤ N / k := Nat.pos_of_ne_zero hnkpos
      have hsum_pp : (∑ m ∈ Ioc 0 (N / k), ‖(longPart V powerLambda m : ℂ) * W (k * m)‖) ≤
          2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) := by
        calc
          _ ≤ ∑ m ∈ Ioc 0 (N / k), if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
            refine sum_le_sum fun m _ => ?_
            rw [norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs]
            apply (abs_longPart_le V powerLambda m).trans
            change |if m.Prime then 0 else ArithmeticFunction.vonMangoldt m| ≤ _
            split_ifs
            · simp
            · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          _ = Chebyshev.psi ((N / k : ℕ) : ℝ) - Chebyshev.theta ((N / k : ℕ) : ℝ) := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
            refine sum_congr rfl fun m _ => by by_cases hp : m.Prime <;> simp [hp]
          _ ≤ 2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) :=
            Chebyshev.psi_sub_theta_le (by exact_mod_cast hnk1)
      have hsqrt_div : Real.sqrt ((N / k : ℕ) : ℝ) ≤ Real.sqrt N / Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_div hNpos.le]
        exact Real.sqrt_le_sqrt Nat.cast_div_le
      have hlog_div : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast hnk1) (by exact_mod_cast Nat.div_le_self N k)
      calc
        _ ≤ ∑ m ∈ Ioc 0 (N / k), ‖(longPart V powerLambda m : ℂ) * W (k * m)‖ := norm_sum_le _ _
        _ ≤ 2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) := hsum_pp
        _ ≤ 2 * (Real.sqrt N / Real.sqrt (k : ℝ)) * Real.log N :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_div (by norm_num)) hlog_div
                (Real.log_nonneg (by exact_mod_cast hnk1)) (by positivity)
        _ = 2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by ring
    calc
      _ ≤ ∑ k ∈ Ioc 1 K, 2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) :=
            (norm_sum_le _ _).trans (sum_le_sum hinner)
      _ = 2 * Real.sqrt N * Real.log N * ∑ k ∈ Ioc 1 K, (1 : ℝ) / Real.sqrt (k : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt N * Real.log N * ∑ k ∈ Ioc 0 K, (1 : ℝ) / Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun k hk => mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2⟩)
                (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ 2 * Real.sqrt N * Real.log N * (2 * Real.sqrt (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_Ioc_le_aux K) (by positivity)
      _ = 4 * (Real.sqrt N * Real.sqrt (K : ℝ)) * Real.log N := by ring
      _ = 4 * Real.sqrt ((N : ℝ) * (K : ℝ)) * Real.log N := by rw [← Real.sqrt_mul hNpos.le]
  have hrect_bd : ‖shortPrimeRectangle K V t‖ ≤
      (2 * Real.sqrt ((N : ℝ) * (K : ℝ)) + 2 * ((N : ℝ) / (K : ℝ) + Real.sqrt N)) * L ^ 2 := by
    have hraw := shortPrimeRectangle_pointwise_bound K hN hVN hprime hb
    have hhq : (harmonic q : ℝ) ≤ 2 * L := by
      have h1' := harmonic_le_one_add_log q
      have h2' : Real.log (q : ℝ) ≤ L :=
        (Real.log_le_log (Nat.cast_pos.2 hprime.pos) (by exact_mod_cast hqN)).trans hlogL
      linarith
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((N : ℝ) * (K : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg K) (by positivity)]
      have hKN_R : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
      nlinarith
    have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt N := hqmax
    have hlog_le_L : Real.log (N : ℝ) ≤ L := hlogL
    have h1' : ((V : ℝ) + (q : ℝ)) * (harmonic q : ℝ) ≤
        ((N : ℝ) / (K : ℝ) + Real.sqrt N) * (2 * L) :=
      mul_le_mul (by linarith) hhq (harmonic_cast_nonneg q) (by positivity)
    have h2' : (K : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) * (K : ℝ)) * L := by
      have hL2 : (1 : ℝ) ≤ 2 * L := by linarith
      calc (K : ℝ) ≤ Real.sqrt ((N : ℝ) * (K : ℝ)) := hK_le_sqrt
        _ = Real.sqrt ((N : ℝ) * (K : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt ((N : ℝ) * (K : ℝ)) * (2 * L) :=
            mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((N : ℝ) * (K : ℝ)) * L := by ring
    calc
      ‖shortPrimeRectangle K V t‖
          ≤ ((K : ℝ) + ((V : ℝ) + (q : ℝ)) * (harmonic q : ℝ)) * Real.log N := hraw
      _ ≤ (2 * Real.sqrt ((N : ℝ) * (K : ℝ)) * L + ((N : ℝ) / (K : ℝ) + Real.sqrt N) * (2 * L)) * L :=
            mul_le_mul (by linarith) hlog_le_L hlog0 (by positivity)
      _ = (2 * Real.sqrt ((N : ℝ) * (K : ℝ)) + 2 * ((N : ℝ) / (K : ℝ) + Real.sqrt N)) * L ^ 2 := by ring
  have heq : mangoldtSum N t + dilatedPrimeSum N K t =
      (mangoldtSum N t - weightedSum (Ioc 0 N) W (vaughanTypeIIWeight 1 V)) +
        weightedSum (Ioc 0 N) W (vaughanTypeIIPower 1 V) + shortPrimeRectangle K V t := by
    rw [vaughanTypeIIWeight_eq_prime_add_power, weightedSum_add, hprime_id]
    ring
  rw [heq]
  have hpow_L : 4 * Real.sqrt ((N : ℝ) * (K : ℝ)) * Real.log N ≤
      4 * L ^ 2 * Real.sqrt ((N : ℝ) * (K : ℝ)) := by
    have hlogL2 : Real.log (N : ℝ) ≤ L ^ 2 := hlogL.trans hLsq
    have := mul_le_mul_of_nonneg_left hlogL2 (show (0 : ℝ) ≤ 4 * Real.sqrt ((N : ℝ) * (K : ℝ)) by positivity)
    linarith
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add htypeI (hpow_bd.trans hpow_L))) hrect_bd)
  have hdiv_nn : 0 ≤ (N : ℝ) / (K : ℝ) := by positivity
  have hsq_nn : 0 ≤ Real.sqrt ((N : ℝ) * (K : ℝ)) := Real.sqrt_nonneg _
  have hsqN_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg L]

/-- Cube-root dilated-prime cancellation: at `K = ⌊N^(1/3)⌋₊`, the quadratic mean of
`mangoldtSum N + dilatedPrimeSum N (cubeRootCut N)` over `band N` is at most `N^(11/6 + δ)`,
saving a full `N^(1/12)` below the `N^(23/12)` target. -/
theorem cube_root_dilated_prime_energy_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N,
        ‖mangoldtSum N ((a q : ℝ) / q) + dilatedPrimeSum N (cubeRootCut N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((11 : ℝ) / 6 + δ) := by
  have hlit : ∀ᶠ N : ℕ in atTop,
      (480 : ℝ) ^ 2 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 4 ≤ (N : ℝ) ^ δ := by
    have h1 : ∀ᶠ N : ℕ in atTop, Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) hN2]
    have h2 : ∀ᶠ N : ℕ in atTop, OAI.Problem337.Vaughan.typeIILogScale N ≤ 3 * Real.log (N : ℝ) := by
      filter_upwards [h1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
        with N hN hlog1
      change 1 ≤ Real.log (N : ℝ) at hlog1
      unfold OAI.Problem337.Vaughan.typeIILogScale
      linarith
    have hbd := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hδ).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / ((480 : ℝ) ^ 2 * 3 ^ 4) by positivity)
    filter_upwards [h2, hbd, eventually_ge_atTop (2 : ℕ)] with N hscale hbdN hN2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    dsimp only [Function.comp_apply] at hbdN
    rw [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 4),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le δ)] at hbdN
    have hpow : (OAI.Problem337.Vaughan.typeIILogScale N) ^ 4 ≤ 3 ^ 4 * (Real.log (N : ℝ)) ^ 4 := by
      calc _ ≤ (3 * Real.log (N : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by linarith [OAI.Problem337.Vaughan.one_le_typeIILogScale N]) hscale 4
        _ = 3 ^ 4 * (Real.log (N : ℝ)) ^ 4 := mul_pow 3 _ 4
    calc (480 : ℝ) ^ 2 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 4
        ≤ (480 : ℝ) ^ 2 * (3 ^ 4 * (Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((480 : ℝ) ^ 2 * 3 ^ 4) * (Real.log (N : ℝ)) ^ 4 := by ring
      _ ≤ ((480 : ℝ) ^ 2 * 3 ^ 4) * ((1 / ((480 : ℝ) ^ 2 * 3 ^ 4)) * (N : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hbdN (by positivity)
      _ = (N : ℝ) ^ δ := by field_simp
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlit
  refine ⟨max K 8, ?_⟩
  intro N hN hN2 a ha
  have hN8 : 8 ≤ N := (le_max_right K 8).trans hN
  have hNK : K ≤ N := (le_max_left K 8).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h8R : (8 : ℝ) ≤ N := by exact_mod_cast hN8
    calc (2 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h8R (by norm_num)
  have hKge : (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (cubeRootCut N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    dsimp [cubeRootCut]; linarith
  have hK1 : 1 ≤ cubeRootCut N := by
    have : (1 : ℝ) ≤ (cubeRootCut N : ℝ) := by linarith
    exact_mod_cast this
  have hKN : cubeRootCut N ≤ N := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hKle : (cubeRootCut N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hdivK : (N : ℝ) / (cubeRootCut N : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [div_le_iff₀ (show (0 : ℝ) < cubeRootCut N by exact_mod_cast (show 0 < cubeRootCut N by omega))]
    have hm : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hKge (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ))]
  have hsqrtNK : Real.sqrt ((N : ℝ) * (cubeRootCut N : ℝ)) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (N : ℝ) * (cubeRootCut N : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hKle hNpos.le
      _ = ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
          rw [← Real.rpow_mul_natCast hNpos.le]
          conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          norm_num
  have hsqrtN : Real.sqrt N ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpt : ∀ q ∈ band N,
      ‖mangoldtSum N ((a q : ℝ) / q) + dilatedPrimeSum N (cubeRootCut N) ((a q : ℝ) / q)‖ ^ 2 ≤
        (480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
    intro q hq
    have hp : Nat.Prime q := (mem_filter.mp hq).2.1
    have hraw := parametric_dilated_prime_cancellation hN2 hK1 hKN hq (ha q hp).2
    have hsum : (N : ℝ) / (cubeRootCut N : ℝ) + Real.sqrt ((N : ℝ) * (cubeRootCut N : ℝ)) +
        Real.sqrt N ≤ 4 * (N : ℝ) ^ (2 / 3 : ℝ) := by linarith
    have hle : ‖mangoldtSum N ((a q : ℝ) / q) + dilatedPrimeSum N (cubeRootCut N) ((a q : ℝ) / q)‖ ≤
        480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
      calc _ ≤ 120 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (4 * (N : ℝ) ^ (2 / 3 : ℝ)) :=
            hraw.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = 480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hexp : Real.sqrt N * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (N : ℝ) ^ δ =
      (N : ℝ) ^ ((11 : ℝ) / 6 + δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  calc
    (∑ q ∈ band N,
      ‖mangoldtSum N ((a q : ℝ) / q) + dilatedPrimeSum N (cubeRootCut N) ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ _q ∈ band N, (480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
          sum_le_sum hpt
    _ = ((band N).card : ℝ) *
          (480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by simp
    _ ≤ Real.sqrt N *
          (480 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (sq_nonneg _)
    _ = Real.sqrt N * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 *
          ((480 : ℝ) ^ 2 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 4) := by ring
    _ ≤ Real.sqrt N * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (N : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left (hK N hNK) (by positivity)
    _ = (N : ℝ) ^ ((11 : ℝ) / 6 + δ) := hexp

/-- Pure middle `k`-band cancellation: for ANY `1 ≤ K₁ ≤ K₂ ≤ N`, every `q ∈ band N`, and
every reduced `b`, the sum over `K₁ < k ≤ K₂` of `primeSumLe (N / k) (k * b / q)` cancels
unconditionally down to `240 * (typeIILogScale N)^2 * (N / K₁ + sqrt (N * K₂) + sqrt N)`.
In particular, the entire band `⌊N^(7/24)⌋ < k ≤ ⌊N^(5/12)⌋` cancels pointwise to
`O(N^(17/24) * (log N)^2)`. -/
theorem middle_dilated_band_cancellation {N K₁ K₂ q b : ℕ} (hN : 2 ≤ N)
    (hK₁ : 1 ≤ K₁) (hK12 : K₁ ≤ K₂) (hK₂ : K₂ ≤ N) (hq : q ∈ band N) (hb : b.Coprime q) :
    ‖∑ k ∈ Ioc K₁ K₂,
        ∑ p ∈ (Ioc 0 (N / k)).filter Nat.Prime,
          (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))‖ ≤
      240 * (OAI.Problem337.Vaughan.typeIILogScale N) ^ 2 *
        ((N : ℝ) / (K₁ : ℝ) + Real.sqrt ((N : ℝ) * (K₂ : ℝ)) + Real.sqrt N) := by
  have hdisj : Disjoint (Ioc 1 K₁) (Ioc K₁ K₂) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have a1 := (mem_Ioc.mp hk1).2
    have a2 := (mem_Ioc.mp hk2).1
    omega
  have hunion : Ioc 1 K₂ = Ioc 1 K₁ ∪ Ioc K₁ K₂ := by
    ext k
    simp only [mem_union, mem_Ioc]
    omega
  have hsub : (∑ k ∈ Ioc K₁ K₂,
        ∑ p ∈ (Ioc 0 (N / k)).filter Nat.Prime,
          (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((b : ℝ) / q) * (k * p : ℕ))) =
      (mangoldtSum N ((b : ℝ) / q) + dilatedPrimeSum N K₂ ((b : ℝ) / q)) -
        (mangoldtSum N ((b : ℝ) / q) + dilatedPrimeSum N K₁ ((b : ℝ) / q)) := by
    unfold dilatedPrimeSum
    rw [hunion, sum_union hdisj]
    ring
  rw [hsub]
  have hb1 := parametric_dilated_prime_cancellation hN hK₁ (hK12.trans hK₂) hq hb
  have hb2 := parametric_dilated_prime_cancellation hN (hK₁.trans hK12) hK₂ hq hb
  have hK₁pos : (0 : ℝ) < K₁ := by exact_mod_cast (show 0 < K₁ by omega)
  have hK12R : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK12
  have hdiv : (N : ℝ) / (K₂ : ℝ) ≤ (N : ℝ) / (K₁ : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) hK₁pos hK12R
  have hsqrt : Real.sqrt ((N : ℝ) * (K₁ : ℝ)) ≤ Real.sqrt ((N : ℝ) * (K₂ : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK12R (Nat.cast_nonneg N))
  have htri := (norm_sub_le _ _).trans (add_le_add hb2 hb1)
  nlinarith [sq_nonneg (OAI.Problem337.Vaughan.typeIILogScale N)]

/-- General `δ`-well-spaced Analytic Large Sieve on `ℝ / ℤ`:
for ANY finite set `X : Finset ℝ` whose elements are `δ`-separated modulo `1` (`δ > 0`),
`∑_{x ∈ X} ‖expSum N c x‖^2 ≤ (π * N + 1 / δ) * ∑_{m < N} ‖c m‖^2`. -/
theorem well_spaced_large_sieve (N : ℕ) (c : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ integerDistance (x - y)) :
    (∑ x ∈ X, ‖expSum N c x‖ ^ 2) ≤
      (Real.pi * (N : ℝ) + 1 / δ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  classical
  by_cases hX : X = ∅
  · subst hX; simp; positivity
  by_cases hN : N = 0
  · subst hN; simp [expSum]
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
  have hδle_one : ∀ (u v : ℝ), u ∈ X → v ∈ X → u ≠ v → δ ≤ 1 / 2 := fun u v hu hv huv =>
    (hsep u hu v hv huv).trans (abs_sub_round _)
  by_cases hcard1 : X.card = 1
  · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [sum_singleton]
    have hcs : ‖expSum N c x₀‖ ^ 2 ≤ (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
      rw [expSum_eq_Ex]
      have h1 : ‖∑ m ∈ range N, c m * Ex ((m : ℝ) * x₀)‖ ≤ ∑ m ∈ range N, ‖c m‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_Ex, mul_one]
      have h2 := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun m => ‖c m‖)
      rw [card_range] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hfac : (N : ℝ) ≤ Real.pi * (N : ℝ) + 1 / δ := by
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hinv : (0 : ℝ) ≤ 1 / δ := by positivity
      nlinarith
    exact hcs.trans (mul_le_mul_of_nonneg_right hfac (sum_nonneg fun _ _ => sq_nonneg _))
  have hδhalf : δ ≤ 1 / 2 := by
    have h2 : 1 < X.card := by
      have hpos : 0 < X.card := Finset.card_pos.mpr hXne
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    exact hδle_one u v hu hv huv
  set Y : Finset ℝ := X.image Int.fract
  have hinj : Set.InjOn Int.fract (X : Set ℝ) := by
    intro x hx y hy heq
    by_contra hne
    have hsep' := hsep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
    have hint : x - y = ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
      have hfx : Int.fract x = x - ⌊x⌋ := rfl
      have hfy : Int.fract y = y - ⌊y⌋ := rfl
      push_cast; linarith
    have h0 : integerDistance (x - y) ≤ 0 := by
      have hle := integerDistance_le_abs_sub_int (x - y) (⌊x⌋ - ⌊y⌋)
      have hsub : x - y - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = 0 := by linarith
      rw [hsub, abs_zero] at hle
      exact hle
    linarith
  have hYne : Y.Nonempty := hXne.image Int.fract
  set u₀ : ℝ := Y.min' hYne
  have hu₀Y : u₀ ∈ Y := Finset.min'_mem Y hYne
  have hYsep : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → δ ≤ |u - v| := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hne : x ≠ y := fun h => huv (by rw [h])
    have h1 := hsep x hx y hy hne
    have hrew : Int.fract x - Int.fract y = (x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
      simp only [Int.fract, Int.cast_sub]; ring
    rw [hrew]
    exact h1.trans (integerDistance_le_abs_sub_int _ _)
  have hYbd : ∀ u ∈ Y, (u₀ - δ / 2) + δ / 2 ≤ u ∧ u ≤ (u₀ - δ / 2 + 1) - δ / 2 := by
    intro u hu
    have hge : u₀ ≤ u := Finset.min'_le Y u hu
    constructor
    · linarith
    · by_cases hueq : u = u₀
      · subst hueq; linarith
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        obtain ⟨x₀, hx₀, hx₀eq⟩ := mem_image.mp hu₀Y
        have hne : x ≠ x₀ := fun h => hueq (by rw [h, hx₀eq])
        have hsep' := hsep x hx x₀ hx₀ hne
        have hrew : Int.fract x - Int.fract x₀ - 1 = (x - x₀) - ((⌊x⌋ - ⌊x₀⌋ + 1 : ℤ) : ℝ) := by
          simp only [Int.fract, Int.cast_add, Int.cast_sub, Int.cast_one]; ring
        have h1 : δ ≤ |Int.fract x - u₀ - 1| := by
          rw [← hx₀eq, hrew]
          exact hsep'.trans (integerDistance_le_abs_sub_int _ _)
        have hlt1 : Int.fract x - u₀ < 1 := by
          have := Int.fract_lt_one x
          have := Int.fract_nonneg x₀
          linarith
        rw [abs_of_neg (by linarith)] at h1
        linarith
  set L : ℝ := (N : ℝ) / 2
  set T : ℝ → ℂ := fun t => Ex (-(L * t)) * expSum N c t
  set Vw : ℕ → ℂ := fun m => (((2 * Real.pi * ((m : ℝ) - L) : ℝ) : ℂ) * Complex.I) * c m
  set Td : ℝ → ℂ := fun t => Ex (-(L * t)) * expSum N Vw t
  have hT_eq : ∀ t, T t = ∑ m ∈ range N, c m * Ex (((m : ℝ) - L) * t) := by
    intro t
    dsimp only [T]
    rw [expSum_eq_Ex, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    calc Ex (-(L * t)) * (c m * Ex ((m : ℝ) * t))
        = c m * (Ex (-(L * t)) * Ex ((m : ℝ) * t)) := by ring
      _ = c m * Ex (((m : ℝ) - L) * t) := by rw [← Ex_add]; congr 2; ring
  have hTd_eq : ∀ t, Td t = ∑ m ∈ range N,
      c m * (Ex (((m : ℝ) - L) * t) * (((2 * Real.pi * ((m : ℝ) - L) : ℝ) : ℂ) * Complex.I)) := by
    intro t
    dsimp only [Td, Vw]
    rw [expSum_eq_Ex, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hm : Ex (-(L * t)) * Ex ((m : ℝ) * t) = Ex (((m : ℝ) - L) * t) := by
      rw [← Ex_add]; congr 1; ring
    calc Ex (-(L * t)) * (((((2 * Real.pi * ((m : ℝ) - L) : ℝ) : ℂ) * Complex.I) * c m) * Ex ((m : ℝ) * t))
        = c m * ((Ex (-(L * t)) * Ex ((m : ℝ) * t)) *
            (((2 * Real.pi * ((m : ℝ) - L) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hm]
  have hT_deriv : ∀ t, HasDerivAt T (Td t) t := by
    intro t
    have hf : T = fun s => ∑ m ∈ range N, c m * Ex (((m : ℝ) - L) * s) := funext hT_eq
    rw [hf, hTd_eq]
    exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_Ex ((m : ℝ) - L) t).const_mul (c m)
  have hcontT : Continuous T := by
    rw [show T = fun s => ∑ m ∈ range N, c m * Ex (((m : ℝ) - L) * s) from funext hT_eq]
    exact continuous_finsetSum _ fun m _ =>
      continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))
  have hcontTd : Continuous Td := by
    rw [show Td = fun s => ∑ m ∈ range N,
        c m * (Ex (((m : ℝ) - L) * s) * (((2 * Real.pi * ((m : ℝ) - L) : ℝ) : ℂ) * Complex.I))
      from funext hTd_eq]
    exact continuous_finsetSum _ fun m _ =>
      continuous_const.mul ((continuous_Ex.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hTnorm : ∀ t, ‖T t‖ = ‖expSum N c t‖ := fun t => by
    dsimp only [T]; rw [norm_mul, norm_Ex, one_mul]
  have hTdnorm : ∀ t, ‖Td t‖ = ‖expSum N Vw t‖ := fun t => by
    dsimp only [Td]; rw [norm_mul, norm_Ex, one_mul]
  set α : ℝ := u₀ - δ / 2
  have hmid : ∀ u ∈ Y,
      ‖T u‖ ^ 2 ≤ (1 / δ) * (∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ ^ 2) +
        ∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ * ‖Td t‖ := by
    intro u _
    have hm := gallagher_midpoint hT_deriv hcontTd u (δ / 2) (by positivity)
    have h2 : 2 * (δ / 2) = δ := by ring
    rwa [h2] at hm
  have hw1 := sum_windows_le (fun t => ‖T t‖ ^ 2) ((continuous_norm.comp hcontT).pow 2)
    (fun _ => sq_nonneg _) δ hδ Y α (α + 1) hYsep hYbd (by linarith)
  have hw2 := sum_windows_le (fun t => ‖T t‖ * ‖Td t‖)
    ((continuous_norm.comp hcontT).mul (continuous_norm.comp hcontTd))
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) δ hδ Y α (α + 1) hYsep hYbd (by linarith)
  have hP1 : (∫ t in α..(α + 1), ‖T t‖ ^ 2) = ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    have hcongr : (∫ t in α..(α + 1), ‖T t‖ ^ 2) =
        ∫ t in α..(α + 1), ‖∑ m ∈ range N, c m * Ex ((m : ℝ) * t)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [hTnorm, expSum_eq_Ex]
    rw [hcongr]
    exact parseval (range N) c α
  have hP2 : (∫ t in α..(α + 1), ‖Td t‖ ^ 2) ≤
      (Real.pi * (N : ℝ)) ^ 2 * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    have hcongr : (∫ t in α..(α + 1), ‖Td t‖ ^ 2) =
        ∫ t in α..(α + 1), ‖∑ m ∈ range N, Vw m * Ex ((m : ℝ) * t)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [hTdnorm, expSum_eq_Ex]
    rw [hcongr, parseval (range N) Vw α, Finset.mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp hm).le
    have habs : |(m : ℝ) - L| ≤ (N : ℝ) / 2 := by
      dsimp [L]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hnormV : ‖Vw m‖ ≤ Real.pi * (N : ℝ) * ‖c m‖ := by
      dsimp only [Vw]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]
      have h1 : 2 * Real.pi * |(m : ℝ) - L| ≤ Real.pi * (N : ℝ) := by
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    calc ‖Vw m‖ ^ 2 ≤ (Real.pi * (N : ℝ) * ‖c m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnormV 2
      _ = (Real.pi * (N : ℝ)) ^ 2 * ‖c m‖ ^ 2 := by ring
  have hcs := integral_mul_norm_le_sqrt hcontT hcontTd (show α ≤ α + 1 by linarith)
  have hcs_bd : Real.sqrt ((∫ t in α..(α + 1), ‖T t‖ ^ 2) * (∫ t in α..(α + 1), ‖Td t‖ ^ 2)) ≤
      Real.pi * (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    have hSnn : 0 ≤ ∑ m ∈ range N, ‖c m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hP1]
    have hmul : (∑ m ∈ range N, ‖c m‖ ^ 2) * (∫ t in α..(α + 1), ‖Td t‖ ^ 2) ≤
        (Real.pi * (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2) ^ 2 := by
      calc _ ≤ (∑ m ∈ range N, ‖c m‖ ^ 2) * ((Real.pi * (N : ℝ)) ^ 2 * ∑ m ∈ range N, ‖c m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hP2 hSnn
        _ = (Real.pi * (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  have hx_eq : ∀ x ∈ X, ‖expSum N c x‖ ^ 2 = ‖T (Int.fract x)‖ ^ 2 := by
    intro x _
    rw [hTnorm]
    have hshift : x = Int.fract x + (⌊x⌋ : ℤ) := by
      simp only [Int.fract]; ring
    conv_lhs => rw [hshift, expSum_periodic_int]
  calc
    (∑ x ∈ X, ‖expSum N c x‖ ^ 2)
        = ∑ x ∈ X, ‖T (Int.fract x)‖ ^ 2 := sum_congr rfl hx_eq
    _ = ∑ u ∈ Y, ‖T u‖ ^ 2 := sum_image_of_inj Int.fract (fun u => ‖T u‖ ^ 2) X hinj
    _ ≤ ∑ u ∈ Y, ((1 / δ) * (∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ ^ 2) +
          ∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ * ‖Td t‖) := sum_le_sum hmid
    _ = (1 / δ) * (∑ u ∈ Y, ∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ ^ 2) +
          ∑ u ∈ Y, ∫ t in (u - δ / 2)..(u + δ / 2), ‖T t‖ * ‖Td t‖ := by
          rw [sum_add_distrib, ← mul_sum]
    _ ≤ (1 / δ) * (∫ t in α..(α + 1), ‖T t‖ ^ 2) + ∫ t in α..(α + 1), ‖T t‖ * ‖Td t‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hw1 (by positivity)) hw2
    _ ≤ (1 / δ) * (∑ m ∈ range N, ‖c m‖ ^ 2) + Real.pi * (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
          rw [hP1]
          exact add_le_add le_rfl (hcs.trans hcs_bd)
    _ = (Real.pi * (N : ℝ) + 1 / δ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by ring

/-- Discrete Fourier indicator identity separating a variable cutoff `m ≤ L` from a fixed ambient
range `range B`: for `0 < B`, `L < B`, `m < B`,
`1_{m ≤ L} = (1/B) * ∑_{t < B} (∑_{j ≤ L} Ex(-j t / B)) * Ex(m t / B)`. -/
theorem indicator_le_eq_discrete_fourier {B L m : ℕ} (hB : 0 < B) (hLB : L < B) (hmB : m < B) :
    (if m ≤ L then (1 : ℂ) else 0) =
      ((1 : ℂ) / (B : ℂ)) *
        ∑ t ∈ range B,
          (∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
            Ex (((m : ℝ) * (t : ℝ)) / (B : ℝ)) := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hBposR : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hswap : (∑ t ∈ range B,
        (∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
          Ex (((m : ℝ) * (t : ℝ)) / (B : ℝ))) =
      ∑ j ∈ range (L + 1), ∑ t ∈ range B,
        Ex ((((m : ℝ) - (j : ℝ)) / (B : ℝ)) * (t : ℝ)) := by
    have hmul : ∀ t ∈ range B,
        (∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
          Ex (((m : ℝ) * (t : ℝ)) / (B : ℝ)) =
        ∑ j ∈ range (L + 1), Ex ((((m : ℝ) - (j : ℝ)) / (B : ℝ)) * (t : ℝ)) := by
      intro t _
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← Ex_add]; congr 1; ring
    rw [sum_congr rfl hmul, Finset.sum_comm]
  have horth : ∀ j ∈ range (L + 1),
      (∑ t ∈ range B, Ex ((((m : ℝ) - (j : ℝ)) / (B : ℝ)) * (t : ℝ))) =
        if j = m then (B : ℂ) else 0 := by
    intro j hj
    have hjB : j < B := lt_of_lt_of_le (mem_range.mp hj) hLB
    by_cases hjm : j = m
    · subst hjm
      rw [ite_eq_left rfl]
      have h0 : Ex 0 = 1 := by simpa using Ex_int 0
      simp [h0]
    · rw [ite_eq_right hjm]
      set θ : ℝ := ((m : ℝ) - (j : ℝ)) / (B : ℝ)
      have hpow : ∀ t : ℕ, Ex (θ * (t : ℝ)) = (Ex θ) ^ t := by
        intro t
        induction t with
        | zero => simpa using Ex_int 0
        | succ s ih => rw [Nat.cast_succ, mul_add, mul_one, Ex_add, ih, pow_succ]
      simp_rw [hpow]
      have hne1 : Ex θ ≠ 1 := by
        intro heq
        have hnorm : ‖Ex θ - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
        rw [norm_Ex_sub_one] at hnorm
        have hsin0 : Real.sin (Real.pi * θ) = 0 := by
          have : |Real.sin (Real.pi * θ)| = 0 := by linarith
          exact abs_eq_zero.mp this
        have hmul_int : ∃ k : ℤ, (m : ℝ) - (j : ℝ) = (k : ℝ) * (B : ℝ) := by
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
          refine ⟨k, ?_⟩
          have hθ : θ = (k : ℝ) := by
            have := mul_left_cancel₀ Real.pi_ne_zero (show Real.pi * θ = Real.pi * k by linarith)
            exact this
          dsimp [θ] at hθ
          exact (div_eq_iff hBposR.ne').mp hθ
        obtain ⟨k, hk⟩ := hmul_int
        have hkZ : (m : ℤ) - (j : ℤ) = k * (B : ℤ) := by exact_mod_cast hk
        have hne0 : (m : ℤ) - (j : ℤ) ≠ 0 := by omega
        have hk_ne0 : k ≠ 0 := by
          intro hk0; rw [hk0, zero_mul] at hkZ; exact hne0 hkZ
        have habs_ge : (B : ℤ) ≤ |(m : ℤ) - (j : ℤ)| := by
          rw [hkZ, abs_mul, abs_of_pos (show (0 : ℤ) < B by exact_mod_cast hB)]
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne0
          nlinarith
        have habs_lt : |(m : ℤ) - (j : ℤ)| < (B : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        omega
      have hpowB : (Ex θ) ^ B = 1 := by
        rw [← hpow B]
        have hBθ : θ * (B : ℝ) = (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) := by
          dsimp [θ]; push_cast; field_simp [hBposR.ne']
        rw [hBθ, Ex_int]
      have hgeom := geom_sum_mul (Ex θ) B
      rw [hpowB, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
  rw [hswap, sum_congr rfl horth]
  by_cases hmL : m ≤ L
  · rw [ite_eq_left hmL]
    have hmem : m ∈ range (L + 1) := mem_range.mpr (Nat.lt_succ_of_le hmL)
    rw [Finset.sum_ite_eq' (range (L + 1)) m (fun _ => (B : ℂ)), ite_eq_left hmem]
    field_simp [hBne]
  · rw [ite_eq_right hmL]
    have hnot : m ∉ range (L + 1) := fun h => hmL (Nat.lt_succ_iff.mp (mem_range.mp h))
    rw [Finset.sum_ite_eq' (range (L + 1)) m (fun _ => (B : ℂ)), ite_eq_right hnot, mul_zero]

/-- Uniform `L^1` envelope weight for the discrete Dirichlet kernel on `range B`. -/
noncomputable def dirichletWeight (B t : ℕ) : ℝ :=
  if t = 0 then 1 else (1 : ℝ) / (2 * (min t (B - t) : ℕ))

private lemma norm_dirichletKernel_le_weight {B L t : ℕ} (hB : 2 ≤ B) (hLB : L < B)
    (ht : t ∈ range B) :
    ‖((1 : ℂ) / (B : ℂ)) *
        ∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))‖ ≤
      dirichletWeight B t := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have htB : t < B := mem_range.mp ht
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  by_cases ht0 : t = 0
  · subst ht0
    unfold dirichletWeight
    rw [ite_eq_left rfl]
    have hle : ‖∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (0 : ℝ)) / (B : ℝ)))‖ ≤ (B : ℝ) := by
      calc _ ≤ ∑ _j ∈ range (L + 1), (1 : ℝ) :=
            (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [norm_Ex])
        _ = ((L + 1 : ℕ) : ℝ) := by simp
        _ ≤ (B : ℝ) := by exact_mod_cast (show L + 1 ≤ B by omega)
    calc (1 / (B : ℝ)) * _ ≤ (1 / (B : ℝ)) * (B : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp
  · unfold dirichletWeight
    rw [ite_eq_right ht0]
    have hmin_pos : (0 : ℝ) < (min t (B - t) : ℕ) := by
      have : 0 < min t (B - t) := Nat.lt_min.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hdist : ((min t (B - t) : ℕ) : ℝ) / (B : ℝ) ≤
        integerDistance (-((t : ℝ) / (B : ℝ))) := by
      have hsymm : integerDistance (-((t : ℝ) / (B : ℝ))) =
          integerDistance ((0 : ℤ) + (t : ℝ) / (B : ℝ)) := by
        have h1 : integerDistance (-((t : ℝ) / (B : ℝ))) ≤
            integerDistance ((t : ℝ) / (B : ℝ)) := by
          have h := integerDistance_le_abs_sub_int (-((t : ℝ) / (B : ℝ))) (-(round ((t : ℝ) / (B : ℝ))))
          have heq1 : -((t : ℝ) / (B : ℝ)) - ((-(round ((t : ℝ) / (B : ℝ))) : ℤ) : ℝ) =
              -((t : ℝ) / (B : ℝ) - (round ((t : ℝ) / (B : ℝ)) : ℝ)) := by push_cast; ring
          rw [heq1, abs_neg] at h
          exact h
        have h2 : integerDistance ((t : ℝ) / (B : ℝ)) ≤
            integerDistance (-((t : ℝ) / (B : ℝ))) := by
          have h := integerDistance_le_abs_sub_int ((t : ℝ) / (B : ℝ)) (-(round (-((t : ℝ) / (B : ℝ)))))
          have heq : (t : ℝ) / (B : ℝ) - ((-(round (-((t : ℝ) / (B : ℝ)))) : ℤ) : ℝ) =
              -(-((t : ℝ) / (B : ℝ)) - (round (-((t : ℝ) / (B : ℝ))) : ℝ)) := by push_cast; ring
          rw [heq, abs_neg] at h
          exact h
        have heq0 : ((0 : ℤ) : ℝ) + (t : ℝ) / (B : ℝ) = (t : ℝ) / (B : ℝ) := by simp
        rw [heq0]
        exact le_antisymm h1 h2
      rw [hsymm]
      exact min_residue_div_le_integerDistance (by omega) htB 0
    have hdist_pos : 0 < integerDistance (-((t : ℝ) / (B : ℝ))) :=
      lt_of_lt_of_le (div_pos hmin_pos hBpos) hdist
    have hphase : (∑ j ∈ range (L + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) =
        ∑ j ∈ range (L + 1), OAI.Problem337.RealPhase.phase ((j : ℝ) * (-((t : ℝ) / (B : ℝ)))) := by
      refine sum_congr rfl fun j _ => ?_
      unfold Ex OAI.Problem337.RealPhase.phase
      congr 1; push_cast; ring
    rw [hphase]
    have henv := OAI.Problem337.RealPhase.norm_sum_phase_le_envelope (-((t : ℝ) / (B : ℝ))) (L + 1)
    unfold OAI.Problem337.RealPhase.envelope at henv
    rw [ite_eq_right hdist_pos.ne'] at henv
    have hbd : ‖∑ j ∈ range (L + 1),
        OAI.Problem337.RealPhase.phase ((j : ℝ) * (-((t : ℝ) / (B : ℝ))))‖ ≤
        (B : ℝ) / (2 * (min t (B - t) : ℕ)) := by
      calc _ ≤ 1 / (2 * integerDistance (-((t : ℝ) / (B : ℝ)))) := henv.trans (min_le_right _ _)
        _ ≤ 1 / (2 * (((min t (B - t) : ℕ) : ℝ) / (B : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (B : ℝ) / (2 * (min t (B - t) : ℕ)) := by field_simp
    calc
      (1 / (B : ℝ)) * _ ≤ (1 / (B : ℝ)) * ((B : ℝ) / (2 * (min t (B - t) : ℕ))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 / (2 * (min t (B - t) : ℕ)) := by field_simp

private lemma sum_dirichletWeight_le (B : ℕ) (hB : 2 ≤ B) :
    (∑ t ∈ range B, dirichletWeight B t) ≤ 1 + (harmonic B : ℝ) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hsplit : range B = insert 0 (Ico 1 B) := by
    ext t; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)]
  have h0 : dirichletWeight B 0 = 1 := by simp [dirichletWeight]
  rw [h0]
  refine add_le_add le_rfl ?_
  have hsum_eq : (∑ t ∈ Ico 1 B, dirichletWeight B t) =
      (1 / (B : ℝ)) * ∑ t ∈ Ico 1 B, (B : ℝ) / (2 * (min t (B - t) : ℕ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have htne : t ≠ 0 := by have := (mem_Ico.mp ht).1; omega
    unfold dirichletWeight
    rw [ite_eq_right htne]
    field_simp
  rw [hsum_eq]
  calc
    (1 / (B : ℝ)) * ∑ t ∈ Ico 1 B, (B : ℝ) / (2 * (min t (B - t) : ℕ))
        ≤ (1 / (B : ℝ)) * ((B : ℝ) * (harmonic B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_min_le_two_harmonic B hB) (by positivity)
    _ = (harmonic B : ℝ) := by field_simp

/-- Dyadic `k`-block of `doublePrimeTail N` restricted to `k ∈ (M, 2 * M]`. -/
noncomputable def dyadicDoublePrimeTail (N M : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Ioc M (2 * M),
    ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
      (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))

/-- Well-Spaced Dyadic Resonance Bound for `doublePrimeTail N`:
if the dilated fractions `{(a q * k : ℝ) / q : q ∈ Q, k ∈ Ioc M (2 * M)}` are pairwise distinct
and `δ`-well-spaced modulo `1`, then the quadratic mean of `dyadicDoublePrimeTail N M` over `Q`
is bounded by
`(1 + H_{N/M + 1})^2 * (π * (N/M + 1) + 1/δ) * (4 + log 4) * N * log N`
`= O((log N)^3 * (N^2 / M + N / δ))`.
In particular, for every dyadic scale `M ≥ N^(1/12)` and spacing `δ ≥ N^(-11/12)` (a full
`N^(1/8)` margin above the generic spacing `N^(-19/24)` of the `≤ N^(19/24)` dilated fractions),
this immediately beats `N^(23/12 + η)`, proving that any violation on `M ∈ [N^(1/12), N^(7/24)]`
must arise from dense cross-modulus dilated-fraction resonance. -/
theorem dyadic_doublePrimeTail_well_spaced_bound {N M : ℕ} (hN : 2 ≤ N)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (Q : Finset ℕ) (a : ℕ → ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ q₁ ∈ Q, ∀ k₁ ∈ Ioc M (2 * M), ∀ q₂ ∈ Q, ∀ k₂ ∈ Ioc M (2 * M),
      (q₁, k₁) ≠ (q₂, k₂) →
        δ ≤ integerDistance (((a q₁ : ℝ) / q₁) * (k₁ : ℝ) - ((a q₂ : ℝ) / q₂) * (k₂ : ℝ))) :
    let B : ℕ := N / M + 1
    (∑ q ∈ Q, ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2) ≤
      (1 + (harmonic B : ℝ)) ^ 2 *
        (Real.pi * (B : ℝ) + 1 / δ) *
          ((Real.log 4 + 4) * (N : ℝ) * Real.log N) := by
  classical
  intro B
  have hB2 : 2 ≤ B := by
    have : 1 ≤ N / M := Nat.div_pos hMN (by omega)
    dsimp [B]; omega
  have hBpos : 0 < B := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  let c : ℕ → ℂ := fun p =>
    if cut17_24 N < p ∧ p.Prime then (Real.log (p : ℕ) : ℂ) else 0
  have htail_fourier : ∀ (q : ℕ) (k : ℕ), k ∈ Ioc M (2 * M) →
      (∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
        (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((a q : ℝ) / q) * (k * p : ℕ))) =
      ∑ t ∈ range B,
        (((1 : ℂ) / (B : ℂ)) * ∑ j ∈ range (N / k + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
          expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ)) := by
    intro q k hk
    have hkM : M ≤ k := (mem_Ioc.mp hk).1.le
    have hNk_lt_B : N / k < B := Nat.lt_succ_of_le (Nat.div_le_div_left hkM (by omega))
    have hlhs : (∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
          (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (((a q : ℝ) / q) * (k * p : ℕ))) =
        ∑ p ∈ range B,
          (if p ≤ N / k then (1 : ℂ) else 0) *
            (c p * Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ)))) := by
      have hsub : (Ioc (cut17_24 N) (N / k)).filter Nat.Prime ⊆ range B := fun p hp =>
        mem_range.mpr (lt_of_le_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).2 hNk_lt_B)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun p hp => ?_
        obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
        obtain ⟨hpV, hpNk⟩ := mem_Ioc.mp hpI
        rw [ite_eq_left hpNk, one_mul]
        dsimp only [c]
        rw [ite_eq_left ⟨hpV, hpp⟩]
        congr 1
        unfold OAI.Problem337.RealPhase.phase Ex
        congr 1; push_cast; ring
      · intro p _ hnot
        by_cases h1 : p ≤ N / k
        · rw [ite_eq_left h1, one_mul]
          by_cases h2 : cut17_24 N < p ∧ p.Prime
          · exact absurd (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2.1, h1⟩, h2.2⟩) hnot
          · dsimp only [c]; rw [ite_eq_right h2, zero_mul]
        · rw [ite_eq_right h1, zero_mul]
    rw [hlhs]
    have hrep : ∀ p ∈ range B,
        (if p ≤ N / k then (1 : ℂ) else 0) * (c p * Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ)))) =
        ∑ t ∈ range B,
          (((1 : ℂ) / (B : ℂ)) * ∑ j ∈ range (N / k + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
            (c p * Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ)))) := by
      intro p hp
      rw [indicator_le_eq_discrete_fourier hBpos hNk_lt_B (mem_range.mp hp),
        Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun t _ => ?_
      have hphase : Ex (((p : ℝ) * (t : ℝ)) / (B : ℝ)) * Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ))) =
          Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))) := by
        rw [← Ex_add]; congr 1; ring
      calc
        ((1 : ℂ) / (B : ℂ)) *
            ((∑ j ∈ range (N / k + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
              Ex (((p : ℝ) * (t : ℝ)) / (B : ℝ))) *
            (c p * Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ))))
            = (((1 : ℂ) / (B : ℂ)) * ∑ j ∈ range (N / k + 1), Ex (-(((j : ℝ) * (t : ℝ)) / (B : ℝ)))) *
                (c p * (Ex (((p : ℝ) * (t : ℝ)) / (B : ℝ)) *
                  Ex ((p : ℝ) * (((a q : ℝ) / q) * (k : ℝ))))) := by ring
        _ = _ := by rw [hphase]
    rw [sum_congr rfl hrep, Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, expSum_eq_Ex]
  have hW_nn : ∀ t, 0 ≤ dirichletWeight B t := fun t => by
    unfold dirichletWeight; split_ifs <;> positivity
  have hharmB_nn : (0 : ℝ) ≤ (harmonic B : ℝ) := harmonic_cast_nonneg B
  have h1h_nn : (0 : ℝ) ≤ 1 + (harmonic B : ℝ) := by linarith
  have hW_sum : (∑ t ∈ range B, dirichletWeight B t) ≤ 1 + (harmonic B : ℝ) :=
    sum_dirichletWeight_le B hB2
  have hq_cs : ∀ q ∈ Q,
      ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2 ≤
        (1 + (harmonic B : ℝ)) * (M : ℝ) *
          ∑ t ∈ range B, dirichletWeight B t *
            ∑ k ∈ Ioc M (2 * M), ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2 := by
    intro q _
    have hnorm_le : ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ≤
        ∑ t ∈ range B, dirichletWeight B t *
          ∑ k ∈ Ioc M (2 * M), ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ := by
      unfold dyadicDoublePrimeTail
      rw [sum_congr rfl (fun k hk => htail_fourier q k hk), Finset.sum_comm]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      have hkM : M ≤ k := (mem_Ioc.mp hk).1.le
      have hNk_lt_B : N / k < B := Nat.lt_succ_of_le (Nat.div_le_div_left hkM (by omega))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_dirichletKernel_le_weight hB2 hNk_lt_B ht) (norm_nonneg _)
    set G : ℕ → ℝ := fun t =>
      ∑ k ∈ Ioc M (2 * M), ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖
    have hcs_t : (∑ t ∈ range B, dirichletWeight B t * G t) ^ 2 ≤
        (∑ t ∈ range B, dirichletWeight B t) * ∑ t ∈ range B, dirichletWeight B t * (G t) ^ 2 := by
      have hsq := sum_mul_sq_le_sq_mul_sq (range B)
        (fun t => Real.sqrt (dirichletWeight B t))
        (fun t => Real.sqrt (dirichletWeight B t) * G t)
      have hl : (∑ t ∈ range B, Real.sqrt (dirichletWeight B t) *
          (Real.sqrt (dirichletWeight B t) * G t)) = ∑ t ∈ range B, dirichletWeight B t * G t := by
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hW_nn t)]
      have hr1 : (∑ t ∈ range B, Real.sqrt (dirichletWeight B t) ^ 2) =
          ∑ t ∈ range B, dirichletWeight B t :=
        sum_congr rfl fun t _ => Real.sq_sqrt (hW_nn t)
      have hr2 : (∑ t ∈ range B, (Real.sqrt (dirichletWeight B t) * G t) ^ 2) =
          ∑ t ∈ range B, dirichletWeight B t * (G t) ^ 2 := by
        refine sum_congr rfl fun t _ => ?_
        rw [mul_pow, Real.sq_sqrt (hW_nn t)]
      rwa [hl, hr1, hr2] at hsq
    have hGsq : ∀ t, (G t) ^ 2 ≤ (M : ℝ) *
        ∑ k ∈ Ioc M (2 * M), ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2 := by
      intro t
      have hcard : ((Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
        have : (Ioc M (2 * M)).card = M := by simp; omega
        exact_mod_cast this
      have h := sq_sum_le_card_mul_sum_sq (s := Ioc M (2 * M))
        (f := fun k => ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖)
      rwa [hcard] at h
    calc
      ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2
          ≤ (∑ t ∈ range B, dirichletWeight B t * G t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∑ t ∈ range B, dirichletWeight B t) * ∑ t ∈ range B, dirichletWeight B t * (G t) ^ 2 := hcs_t
      _ ≤ (1 + (harmonic B : ℝ)) * ∑ t ∈ range B, dirichletWeight B t *
            ((M : ℝ) * ∑ k ∈ Ioc M (2 * M),
              ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2) :=
            mul_le_mul hW_sum (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hGsq t) (hW_nn t))
              (sum_nonneg fun t _ => mul_nonneg (hW_nn t) (sq_nonneg _)) h1h_nn
      _ = (1 + (harmonic B : ℝ)) * (M : ℝ) *
            ∑ t ∈ range B, dirichletWeight B t *
              ∑ k ∈ Ioc M (2 * M),
                ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2 := by
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine sum_congr rfl fun t _ => by ring
  have hslice : ∀ t ∈ range B,
      (∑ q ∈ Q, ∑ k ∈ Ioc M (2 * M),
        ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2) ≤
      (Real.pi * (B : ℝ) + 1 / δ) * ∑ p ∈ range B, ‖c p‖ ^ 2 := by
    intro t _
    let pts : ℕ × ℕ → ℝ := fun z => ((a z.1 : ℝ) / z.1) * (z.2 : ℝ) + (t : ℝ) / (B : ℝ)
    set S := Q ×ˢ Ioc M (2 * M)
    have hinj : Set.InjOn pts (S : Set (ℕ × ℕ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      obtain ⟨hq₁, hk₁⟩ := mem_product.mp (Finset.mem_coe.mp hz₁)
      obtain ⟨hq₂, hk₂⟩ := mem_product.mp (Finset.mem_coe.mp hz₂)
      have hs := hsep z₁.1 hq₁ z₁.2 hk₁ z₂.1 hq₂ z₂.2 hk₂ hne
      have hdiff : ((a z₁.1 : ℝ) / z₁.1) * (z₁.2 : ℝ) - ((a z₂.1 : ℝ) / z₂.1) * (z₂.2 : ℝ) = 0 := by
        dsimp only [pts] at heq; linarith
      rw [hdiff] at hs
      have h0 : integerDistance 0 = 0 := by
        rw [integerDistance_eq_abs_of_le_half (by norm_num)]; simp
      linarith
    have hXsep : ∀ x ∈ S.image pts, ∀ y ∈ S.image pts, x ≠ y → δ ≤ integerDistance (x - y) := by
      intro x hx y hy hxy
      obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hx
      obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hy
      obtain ⟨hq₁, hk₁⟩ := mem_product.mp hz₁
      obtain ⟨hq₂, hk₂⟩ := mem_product.mp hz₂
      have hne : z₁ ≠ z₂ := fun h => hxy (by rw [h])
      have hsub : pts z₁ - pts z₂ =
          ((a z₁.1 : ℝ) / z₁.1) * (z₁.2 : ℝ) - ((a z₂.1 : ℝ) / z₂.1) * (z₂.2 : ℝ) := by
        dsimp only [pts]; ring
      rw [hsub]
      exact hsep z₁.1 hq₁ z₁.2 hk₁ z₂.1 hq₂ z₂.2 hk₂ hne
    have hprod_sum : (∑ q ∈ Q, ∑ k ∈ Ioc M (2 * M),
          ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2) =
        ∑ x ∈ S.image pts, ‖expSum B c x‖ ^ 2 := by
      rw [← Finset.sum_product']
      exact sum_image_of_inj pts (fun x => ‖expSum B c x‖ ^ 2) S hinj
    rw [hprod_sum]
    exact well_spaced_large_sieve B c hδ (S.image pts) hXsep
  have hc_l2 : (M : ℝ) * ∑ p ∈ range B, ‖c p‖ ^ 2 ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hBN : N / M ≤ N := Nat.div_le_self N M
    have hsum_le : (∑ p ∈ range B, ‖c p‖ ^ 2) ≤ (Real.log 4 + 4) * ((N / M : ℕ) : ℝ) * Real.log N := by
      have h1 : (∑ p ∈ range B, ‖c p‖ ^ 2) ≤
          ∑ p ∈ range B, ArithmeticFunction.vonMangoldt p * Real.log N := by
        refine sum_le_sum fun p hp => ?_
        have hpN : p ≤ N := by
          have : p ≤ N / M := Nat.lt_succ_iff.mp (mem_range.mp hp)
          exact this.trans hBN
        dsimp only [c]
        split_ifs with hcond
        · have hpp : p.Prime := hcond.2
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)), sq,
            ArithmeticFunction.vonMangoldt_apply_prime hpp]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.2 hpp.pos) (by exact_mod_cast hpN))
            (Real.log_nonneg (by exact_mod_cast hpp.one_le))
        · simp [mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog0]
      have hcheb : (∑ p ∈ range B, ArithmeticFunction.vonMangoldt p) ≤
          (Real.log 4 + 4) * ((N / M : ℕ) : ℝ) := by
        have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N / M))
        have heq : Chebyshev.psi ((N / M : ℕ) : ℝ) =
            ∑ p ∈ range B, ArithmeticFunction.vonMangoldt p := by
          dsimp [B]
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]
        rwa [← heq]
      calc _ ≤ (∑ p ∈ range B, ArithmeticFunction.vonMangoldt p) * Real.log N := by
            rw [sum_mul]; exact h1
        _ ≤ (Real.log 4 + 4) * ((N / M : ℕ) : ℝ) * Real.log N :=
            mul_le_mul_of_nonneg_right hcheb hlog0
    have hMdiv : (M : ℝ) * ((N / M : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : M * (N / M) ≤ N := Nat.mul_div_le N M
      exact_mod_cast this
    calc
      (M : ℝ) * ∑ p ∈ range B, ‖c p‖ ^ 2
          ≤ (M : ℝ) * ((Real.log 4 + 4) * ((N / M : ℕ) : ℝ) * Real.log N) :=
            mul_le_mul_of_nonneg_left hsum_le hMpos.le
      _ = (Real.log 4 + 4) * ((M : ℝ) * ((N / M : ℕ) : ℝ)) * Real.log N := by ring
      _ ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log N := by gcongr
  calc
    (∑ q ∈ Q, ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ q ∈ Q, ((1 + (harmonic B : ℝ)) * (M : ℝ) *
            ∑ t ∈ range B, dirichletWeight B t *
              ∑ k ∈ Ioc M (2 * M),
                ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2) :=
          sum_le_sum hq_cs
    _ = (1 + (harmonic B : ℝ)) * (M : ℝ) *
          ∑ t ∈ range B, dirichletWeight B t *
            (∑ q ∈ Q, ∑ k ∈ Ioc M (2 * M),
              ‖expSum B c (((a q : ℝ) / q) * (k : ℝ) + (t : ℝ) / (B : ℝ))‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine sum_congr rfl fun t _ => (Finset.mul_sum ..).symm
    _ ≤ (1 + (harmonic B : ℝ)) * (M : ℝ) *
          ∑ t ∈ range B, dirichletWeight B t *
            ((Real.pi * (B : ℝ) + 1 / δ) * ∑ p ∈ range B, ‖c p‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (mul_nonneg h1h_nn hMpos.le)
          exact mul_le_mul_of_nonneg_left (hslice t ht) (hW_nn t)
    _ = (1 + (harmonic B : ℝ)) * (∑ t ∈ range B, dirichletWeight B t) *
          (Real.pi * (B : ℝ) + 1 / δ) * ((M : ℝ) * ∑ p ∈ range B, ‖c p‖ ^ 2) := by
          rw [← Finset.sum_mul]; ring
    _ ≤ (1 + (harmonic B : ℝ)) * (1 + (harmonic B : ℝ)) *
          (Real.pi * (B : ℝ) + 1 / δ) * ((Real.log 4 + 4) * (N : ℝ) * Real.log N) := by
          have h1 : (1 + (harmonic B : ℝ)) * (∑ t ∈ range B, dirichletWeight B t) ≤
              (1 + (harmonic B : ℝ)) * (1 + (harmonic B : ℝ)) :=
            mul_le_mul_of_nonneg_left hW_sum h1h_nn
          have h2 : (1 + (harmonic B : ℝ)) * (∑ t ∈ range B, dirichletWeight B t) *
              (Real.pi * (B : ℝ) + 1 / δ) ≤
              (1 + (harmonic B : ℝ)) * (1 + (harmonic B : ℝ)) * (Real.pi * (B : ℝ) + 1 / δ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          exact mul_le_mul h2 hc_l2 (mul_nonneg hMpos.le (sum_nonneg fun _ _ => sq_nonneg _))
            (mul_nonneg (mul_nonneg h1h_nn h1h_nn) (by positivity))
    _ = (1 + (harmonic B : ℝ)) ^ 2 * (Real.pi * (B : ℝ) + 1 / δ) *
          ((Real.log 4 + 4) * (N : ℝ) * Real.log N) := by ring

/-- Concrete threshold corollary: for every `η > 0`, on any dyadic scale `M ≥ N^(1/12)` and any
modulus subset `Q` whose dilated fractions `a q * k / q` (`k ∈ (M, 2M]`) are `N^(-11/12)`-spaced
modulo `1`, the dyadic `doublePrimeTail` energy is eventually `≤ N^(23/12 + η)`. -/
theorem dyadic_well_spaced_breaks_target_eventually (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℕ,
      (N : ℝ) ^ (1 / 12 : ℝ) ≤ (M : ℝ) → M ≤ N →
      ∀ Q : Finset ℕ, ∀ a : ℕ → ℕ,
        (∀ q₁ ∈ Q, ∀ k₁ ∈ Ioc M (2 * M), ∀ q₂ ∈ Q, ∀ k₂ ∈ Ioc M (2 * M),
          (q₁, k₁) ≠ (q₂, k₂) →
            (N : ℝ) ^ (-(11 / 12 : ℝ)) ≤
              integerDistance (((a q₁ : ℝ) / q₁) * (k₁ : ℝ) - ((a q₂ : ℝ) / q₂) * (k₂ : ℝ))) →
        (∑ q ∈ Q, ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
  let C : ℝ := 16 * (2 * Real.pi + 1) * (Real.log 4 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbd := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / C by positivity)
  have hlog1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hbd.and hlog1)
  refine ⟨max K 2, ?_⟩
  intro N hN hN2 M hMlow hMN Q a hsep
  obtain ⟨hbdN, hlogN1⟩ := hK N ((le_max_left K 2).trans hN)
  change 1 ≤ Real.log (N : ℝ) at hlogN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := (Real.one_le_rpow hN1 (by norm_num)).trans hMlow
    exact_mod_cast this
  have hδpos : 0 < (N : ℝ) ^ (-(11 / 12 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hbase := dyadic_doublePrimeTail_well_spaced_bound hN2 hM1 hMN Q a hδpos hsep
  set B : ℕ := N / M + 1
  have h1h_nn : (0 : ℝ) ≤ 1 + (harmonic B : ℝ) := by
    linarith [harmonic_cast_nonneg B]
  have hharm : 1 + (harmonic B : ℝ) ≤ 4 * Real.log (N : ℝ) := by
    have h1 := harmonic_le_one_add_log B
    have h2 : Real.log (B : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      have hB2N : (B : ℝ) ≤ 2 * (N : ℝ) := by
        have hBN1 : B ≤ N + 1 := Nat.add_le_add_right (Nat.div_le_self N M) 1
        have : B ≤ 2 * N := by omega
        exact_mod_cast this
      exact Real.log_le_log (by positivity) hB2N
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3' : Real.log (2 * (N : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      linarith
    linarith
  have hB_le_rpow : (B : ℝ) ≤ 2 * (N : ℝ) ^ (11 / 12 : ℝ) := by
    have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ) := by
      have h1 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h2 : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.2 (by omega))]
        have hm : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        nlinarith [mul_le_mul_of_nonneg_left hMlow (Real.rpow_nonneg hNpos.le (11 / 12 : ℝ))]
      exact h1.trans h2
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hBcast : (B : ℝ) = ((N / M : ℕ) : ℝ) + 1 := by dsimp [B]; push_cast; ring
    linarith
  have hinv_δ : 1 / (N : ℝ) ^ (-(11 / 12 : ℝ)) = (N : ℝ) ^ (11 / 12 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hNpos.le, neg_neg]
  have hfac : Real.pi * (B : ℝ) + 1 / (N : ℝ) ^ (-(11 / 12 : ℝ)) ≤
      (2 * Real.pi + 1) * (N : ℝ) ^ (11 / 12 : ℝ) := by
    rw [hinv_δ]
    nlinarith [Real.pi_pos]
  dsimp only [Function.comp_apply] at hbdN
  rw [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hbdN
  have hClog : C * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ η := by
    calc C * (Real.log (N : ℝ)) ^ 3 ≤ C * ((1 / C) * (N : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left hbdN hC.le
      _ = (N : ℝ) ^ η := by field_simp
  have hexp : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) * (N : ℝ) ^ η = (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
    conv_lhs => lhs; rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  calc
    (∑ q ∈ Q, ‖dyadicDoublePrimeTail N M ((a q : ℝ) / q)‖ ^ 2)
        ≤ (1 + (harmonic B : ℝ)) ^ 2 *
            (Real.pi * (B : ℝ) + 1 / (N : ℝ) ^ (-(11 / 12 : ℝ))) *
            ((Real.log 4 + 4) * (N : ℝ) * Real.log N) := hbase
    _ ≤ (4 * Real.log (N : ℝ)) ^ 2 *
          ((2 * Real.pi + 1) * (N : ℝ) ^ (11 / 12 : ℝ)) *
          ((Real.log 4 + 4) * (N : ℝ) * Real.log N) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ h1h_nn hharm 2) hfac (by positivity) (by positivity))
            (by positivity)
    _ = (C * (Real.log (N : ℝ)) ^ 3) * ((N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ)) := by
          dsimp [C]; ring
    _ ≤ (N : ℝ) ^ η * ((N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hClog (by positivity)
    _ = (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) * (N : ℝ) ^ η := by ring
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + η) := hexp

end GoldbachAstraProgress
