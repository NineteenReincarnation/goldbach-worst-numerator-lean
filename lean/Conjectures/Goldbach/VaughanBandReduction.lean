import Mathlib
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

/-!
At rational points with denominators between the half square root and
square root, the cube-root Vaughan decomposition leaves a Type II sum
with a uniform bound for the other terms. Higher prime powers in the
Type II factor lie in products divisible by a square of large root.
-/

namespace GoldbachVaughanBand

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OAI.Problem337.Vaughan

def band (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)

noncomputable def cubeRootGapCut (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- The Type II convolution with both cutoffs at the cube root. -/
noncomputable def cubeTypeIIWeight (N : ℕ) : ArithmeticFunction ℝ :=
  typeIICoefficient (cubeRootGapCut N) *
    longPart (cubeRootGapCut N) ArithmeticFunction.vonMangoldt

private theorem cube_band_envelopes (N q : ℕ) (hN : 2 ≤ N) (hq : q ∈ band N) :
    (N : ℝ) / q + (cubeRootGapCut N : ℝ) + q ≤ 4 * (N : ℝ)^(2/3 : ℝ) ∧
    (N : ℝ) / q + (cubeRootGapCut N : ℝ) * cubeRootGapCut N + q ≤
      4 * (N : ℝ)^(2/3 : ℝ) := by
  let X := (N : ℝ)^(2/3 : ℝ)
  have hq' := mem_filter.mp hq
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hqr : (0 : ℝ) < q := Nat.cast_pos.2 hq'.2.1.pos
  have hqmax : (q : ℝ) ≤ Real.sqrt N :=
    (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast (mem_Icc.mp hq'.1).2).trans
      Real.nat_sqrt_le_real_sqrt
  have hqmin : Real.sqrt N ≤ 2 * q := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by
      have hh : (N : ℝ) ≤ 4 * (q : ℝ)^2 := by exact_mod_cast hq'.2.2
      nlinarith only [hh]⟩
  have hroot : Real.sqrt N ≤ X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hdiv : (N : ℝ) / q ≤ 2 * X := by
    apply (div_le_iff₀ hqr).2
    have hh := mul_le_mul_of_nonneg_left hqmin (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt hn.le] at hh
    apply hh.trans
    calc
      _ = 2 * Real.sqrt N * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hroot]) hqr.le
  have hu : (cubeRootGapCut N : ℝ) ≤ (N : ℝ)^(1/3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hu' : (cubeRootGapCut N : ℝ) ≤ X :=
    hu.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  have hsquare : (cubeRootGapCut N : ℝ) * cubeRootGapCut N ≤ X := by
    rw [← sq]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans_eq
    dsimp only [X]
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  constructor <;> linarith only [hdiv, hu', hsquare, hqmax.trans hroot]

/-- With both cutoffs at the cube root, the short term and both Type I sums
fit the band budget at every reduced rational point. -/
theorem cube_typeI_terms_bound (N q b : ℕ) (hN : 2 ≤ N) (hq : q ∈ band N)
    (hb : b.Coprime q) :
    let W : ℕ → ℂ := fun k => OAI.Problem337.VaughanBilinear.phase (((b : ℝ)/q) * k)
    ‖weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
        weightedSum (Ioc 0 N) W (cubeTypeIIWeight N)‖ ≤
      97 * (typeIILogScale N)^2 * (N : ℝ)^(2/3 : ℝ) := by
  let t := (b : ℝ) / q
  let U := cubeRootGapCut N
  let W : ℕ → ℂ := fun k => OAI.Problem337.VaughanBilinear.phase (t * k)
  let L := typeIILogScale N
  let X := (N : ℝ)^(2/3 : ℝ)
  have hp := (mem_filter.mp hq).2.1
  have hqN : q ≤ N := (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.sqrt_le_self _)
  have ht : |t - ((b : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ)^2 := by simp [t]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := one_le_typeIILogScale N
  have hLsq : L ≤ L^2 := by nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L by linarith)]
  have he := cube_band_envelopes N q hN hq
  have h1 := OAI.Problem337.VaughanHyperbolic.first_typeI_normalized_bound
    t (b : ℤ) q hp.pos hb.isCoprime ht N U (by omega) hqN
  have h2 := OAI.Problem337.VaughanHyperbolic.second_typeI_normalized_bound
    t (b : ℤ) q hp.pos hb.isCoprime ht N U U (by omega) hqN
  simp only [OAI.Problem337.Vaughan.realPhase_eq_bilinear_phase] at h1 h2
  have ha : ‖weightedSum (Ioc 0 N) W
      (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤ 16 * L^2 * (4*X) :=
    h1.trans (mul_le_mul_of_nonneg_left he.1 (by positivity))
  have hc : ‖weightedSum (Ioc 0 N) W (typeICoefficient U U * ζ)‖ ≤ 8 * L^2 * (4*X) :=
    h2.trans (mul_le_mul_of_nonneg_left he.2 (by positivity))
  have hU : (U : ℝ) ≤ X :=
    (Nat.floor_le (Real.rpow_nonneg hn.le (1/3 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  have hUN : U ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hv : ‖weightedSum (Ioc 0 N) W (shortPart U ArithmeticFunction.vonMangoldt)‖ ≤ X * L^2 := by
    apply (norm_short_vonMangoldt_sum_le N U W (by intro k _; simp [W])).trans
    apply mul_le_mul hU ((log_nat_le_typeIILogScale N U hUN).trans hLsq)
      (Real.log_natCast_nonneg _) (by positivity)
  have hsplit : weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
      weightedSum (Ioc 0 N) W (cubeTypeIIWeight N) =
      weightedSum (Ioc 0 N) W (shortPart U ArithmeticFunction.vonMangoldt) +
        weightedSum (Ioc 0 N) W (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) -
        weightedSum (Ioc 0 N) W (typeICoefficient U U * ζ) := by
    rw [weighted_identity _ _ U U]
    change _ + weightedSum (Ioc 0 N) W (cubeTypeIIWeight N) -
      weightedSum (Ioc 0 N) W (cubeTypeIIWeight N) = _
    ring
  change ‖weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
    weightedSum (Ioc 0 N) W (cubeTypeIIWeight N)‖ ≤ 97 * L^2 * X
  rw [hsplit]
  calc
    _ ≤ X * L^2 + 16 * L^2 * (4*X) + 8 * L^2 * (4*X) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv ha)) hc)
    _ = _ := by ring

/-- The support of integers which are divisible by a square with root above D. -/
def largeSquareSupport (N D : ℕ) : Finset ℕ := by
  classical
  exact (Ioc D N).biUnion (fun d => (range (N+1)).filter (fun k => k ≠ 0 ∧ d^2 ∣ k))

theorem large_square_support_card (N D : ℕ) (hD : 0 < D) (hDN : D ≤ N) :
    ((largeSquareSupport N D).card : ℝ) ≤ (N : ℝ) / D := by
  classical
  have hc := card_biUnion_le (s := Ioc D N)
    (t := fun d => (range (N+1)).filter (fun k => k ≠ 0 ∧ d^2 ∣ k))
  simp_rw [Nat.card_multiples'] at hc
  calc
    _ ≤ ∑ d ∈ Ioc D N, ((N / d^2 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ d ∈ Ioc D N, (N : ℝ) / (d : ℝ)^2 := by
      apply sum_le_sum
      intro d hd
      have hdpos := hD.trans (mem_Ioc.mp hd).1
      exact (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).2 (by
        exact_mod_cast Nat.div_mul_le_self N (d^2))
    _ = (N : ℝ) * ∑ d ∈ Ioc D N, ((d : ℝ)^2)⁻¹ := by
      simp only [mul_sum, div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hD.ne' hDN).trans (sub_le_self _ (by positivity))

theorem prime_power_large_square {k U D : ℕ} (hD : D^3 ≤ U)
    (hk : IsPrimePow k) (hn : ¬k.Prime) (hU : U < k) :
    ∃ d : ℕ, D < d ∧ d^2 ∣ k := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_def k).mp hk
  have hp' := Nat.prime_iff.mpr hp
  have ha₂ : 2 ≤ a := by
    by_contra! he
    have hr : a = 1 := by omega
    exact hn (by simpa only [hr, pow_one] using hp')
  let d := p^(a/2)
  have hd : d^2 ∣ p^a := by
    change (p^(a/2))^2 ∣ p^a
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hlarge : D < d := by
    by_contra! h
    have hd₀ : p^a ≤ d^3 := by
      change p^a ≤ (p^(a/2))^3
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp'.pos (by omega)
    exact not_le_of_gt hU (hd₀.trans ((Nat.pow_le_pow_left h 3).trans hD))
  exact ⟨d, hlarge, hd⟩

noncomputable def powerLambda : ArithmeticFunction ℝ :=
  ⟨fun k => if k.Prime then 0 else ArithmeticFunction.vonMangoldt k, by simp⟩

theorem vaughan_long_pp_support (N U D k : ℕ) (hD : D^3 ≤ U) (hk : k ≤ N)
    (hnot : k ∉ largeSquareSupport N D) :
    (OAI.Problem337.Vaughan.typeIICoefficient U * OAI.Problem337.Vaughan.longPart U powerLambda) k = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  have hprod := Nat.mem_divisorsAntidiagonal.mp hx
  have hg : OAI.Problem337.Vaughan.longPart U powerLambda x.2 = 0 := by
    by_cases hu : U < x.2
    · rw [OAI.Problem337.Vaughan.longPart, ArithmeticFunction.coe_mk, ite_eq_left hu]
      change (if x.2.Prime then 0 else ArithmeticFunction.vonMangoldt x.2) = 0
      by_cases hp : x.2.Prime
      · simp [hp]
      · rw [ite_eq_right hp]
        by_contra! hz
        obtain ⟨d, hdD, hd⟩ := prime_power_large_square hD
          (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz) hp hu
        have hxk : x.2 ∣ k := ⟨x.1, by rw [mul_comm]; exact hprod.1.symm⟩
        have hdk : d^2 ∣ k := hd.trans hxk
        have hd2 : d^2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod.2) hdk
        have hdN : d ≤ N := by
          apply le_trans _ (hd2.trans hk)
          have hdn : 1 ≤ d := by omega
          nlinarith only [mul_le_mul_of_nonneg_right hdn (Nat.zero_le d)]
        exact hnot (mem_biUnion.mpr ⟨d, mem_Ioc.mpr ⟨hdD, hdN⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), hprod.2, hdk⟩⟩)
    · simp [OAI.Problem337.Vaughan.longPart, hu]
  rw [hg, mul_zero]

set_option maxHeartbeats 500000 in
/-- A weighted sum of hyperbolic intervals can be grouped by the product
index when each weight is bounded and the indices are divisors of that product. -/
theorem weighted_divisor_intervals_bound
    (α : ℝ) (a : ℤ) (q N A : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (c : ℕ → ℕ → ℂ) (L : ℕ → ℕ → ℕ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ r ≤ N, ∀ d ∈ r.divisors, ‖c r d‖ ≤ C)
    (hd : ∀ r ≤ N, (r.divisors.card : ℝ) ≤ D) :
    ‖∑ r ∈ Ioc 0 (min A N), ∑ d ∈ r.divisors, c r d *
      ∑ k ∈ Ioc (L r d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))‖ ≤
      2 * C * D * OAI.Problem337.RealTypeI.hyperbolicCost (N : ℝ) (min A N) q := by
  let f (r k : ℕ) : ℂ := OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))
  let B (r : ℕ) : ℝ := OAI.Problem337.RationalPhaseSpacing.truncatedInv
    ((N : ℝ) / r) (OAI.Problem337.RationalPhaseSpacing.intDistance (α * r))
  have hB (r : ℕ) : 0 ≤ B r :=
    OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
  have hinterval (r l : ℕ) : ‖∑ k ∈ Ioc l (N / r), f r k‖ ≤ 2 * B r := by
    by_cases hl : l ≤ N / r
    · have hs : Ioc l (N / r) = Ioc 0 (N / r) \ Ioc 0 l := by
        ext k
        simp only [mem_Ioc, mem_sdiff]
        omega
      have hsub : Ioc 0 l ⊆ Ioc 0 (N / r) := fun _ hk => mem_Ioc.mpr
        ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hl⟩
      rw [hs, eq_sub_of_add_eq (sum_sdiff hsub : (∑ k ∈ Ioc 0 (N / r) \ Ioc 0 l, f r k) +
        (∑ k ∈ Ioc 0 l, f r k) = ∑ k ∈ Ioc 0 (N / r), f r k)]
      exact (norm_sub_le _ _).trans (by
        rw [two_mul]
        exact add_le_add
          (OAI.Problem337.VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N r _ le_rfl)
          (OAI.Problem337.VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N r _ hl))
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hl), sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (hB r)
  have hfiber (r : ℕ) (hr : r ≤ N) :
      ‖∑ d ∈ r.divisors, c r d * ∑ k ∈ Ioc (L r d) (N / r), f r k‖ ≤
        (2 * C * D) * B r := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ r.divisors, C * (2 * B r) := by
        apply sum_le_sum
        intro d hmem
        rw [norm_mul]
        exact mul_le_mul (hc r hr d hmem) (hinterval r (L r d)) (norm_nonneg _) hC
      _ = (r.divisors.card : ℝ) * (C * (2 * B r)) := by simp
      _ ≤ D * (C * (2 * B r)) :=
        mul_le_mul_of_nonneg_right (hd r hr) (mul_nonneg hC (mul_nonneg (by norm_num) (hB r)))
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Ioc 0 (min A N), (2 * C * D) * B r := by
      exact sum_le_sum (fun r hr => hfiber r ((mem_Ioc.mp hr).2.trans (min_le_right _ _)))
    _ = (2 * C * D) * ∑ r ∈ Ioc 0 (min A N), B r := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (OAI.Problem337.VaughanHyperbolic.sum_variable_reciprocal_Ioc_le
        α a q hq hcop happrox N (min A N)) (by positivity)

/-- Away from 1, the long Type II coefficient is the negative short Möbius sum. -/
theorem typeII_eq_neg_short_moebius_sum (U m : ℕ) (hm : m ≠ 1) :
    typeIICoefficient U m = -∑ d ∈ m.divisors, shortPart U (μ : ArithmeticFunction ℝ) d := by
  rw [typeIICoefficient, longPart_eq_sub_shortPart, sub_mul,
    ArithmeticFunction.coe_moebius_mul_coe_zeta]
  change (1 : ArithmeticFunction ℝ) m - (shortPart U (μ : ArithmeticFunction ℝ) * ζ) m = _
  rw [ArithmeticFunction.one_apply_ne hm, zero_sub, ArithmeticFunction.coe_mul_zeta_apply]

/-- The portion with product (r=dp) at most (A) after expanding the
short Möbius divisor sum, with (p) restricted to the long prime factor. -/
noncomputable def shortDivisorPrimePart (U N A : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ Ioc 0 (min A N), ∑ d ∈ r.divisors,
    (if d ≤ U ∧ U < r / d ∧ (r / d).Prime then
      -((μ d : ℝ) : ℂ) * (Real.log (r / d : ℕ) : ℂ) else 0) *
    ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))

theorem short_divisor_prime_bound
    (α : ℝ) (a : ℤ) (q U N A : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (D : ℝ) (hD : 0 ≤ D) (hd : ∀ r ≤ N, (r.divisors.card : ℝ) ≤ D) :
    ‖shortDivisorPrimePart U N A α‖ ≤
      2 * Real.log N * D * OAI.Problem337.RealTypeI.hyperbolicCost (N : ℝ) (min A N) q := by
  unfold shortDivisorPrimePart
  refine weighted_divisor_intervals_bound α a q N A hq hcop happrox _ _
    (Real.log N) D (Real.log_natCast_nonneg N) hD ?_ hd
  intro r hr d _
  split_ifs with h
  · simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_natCast_nonneg (r / d))]
    have hl : Real.log (r / d : ℕ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast h.2.2.pos)
        (by exact_mod_cast (Nat.div_le_self r d).trans hr)
    exact (mul_le_mul (abs_real_moebius_le_one d) hl (Real.log_natCast_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · simpa using Real.log_natCast_nonneg N

end GoldbachVaughanBand
