import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Task62d5ff312e34770dc228a989

/-!
# Vaughan Band Reductions for the Worst-Numerator Quadratic Mean

This module advances the Vaughan Type II route for the Goldbach worst-numerator
quadratic-mean problem (`L-goldbach-worst-numerator-quadratic-mean`).

Main verified unconditional results proved below (zero custom assumptions):
1. `card_divisors_le_rpow`: elementary divisor bound `d(n) ≤ C * n ^ ε`.
2. `cube_typeII_power_energy_eventually`: the higher-prime-power contribution
   inside the cube-root Vaughan Type II weight has quadratic mean over `band N`
   bounded by `N ^ (17 / 9 + δ)` (saving `N ^ (1 / 36)` below `N ^ (23 / 12)`),
   combining large-square support cardinality with the selected large sieve.
3. `vaughan_prime_typeII_split`: exact algebraic identity splitting the
   prime-supported Vaughan Type II sum (for arbitrary cutoffs `1 ≤ U`, `V`, `A`)
   into `shortDivisorPrimePartUV U V N A α + longDivisorPrimePartUV U V N A α`.
4. `short_divisor_prime_energy_eventually`: quadratic-mean bound `N ^ (23 / 12 + δ)`
   over `band N` for `shortDivisorPrimePartUV` at `A = ⌊N ^ (17 / 24)⌋₊`.
5. `longDivisorPrimePart_cube_support`: every nonzero triple `(d, p, k)` in the
   remaining cube-root Vaughan sum satisfies `d ≤ ⌊N ^ (1 / 3)⌋₊`, `p` prime
   with `N ^ (3 / 8) < p`, `2 ≤ k`, `k < N ^ (7 / 24)`, and `d * p * k ≤ N`.
6. `general_vaughan_band_reduction_iff`, `cube_vaughan_reduction_iff`, and
   `asymmetric_vaughan_reduction_iff`: lossless equivalences reducing the frozen
   target statement to `longDivisorPrimePartUV` summed only over `lowBand N`
   (moduli with fewer than `N ^ (11 / 60)` large numerators, wired through
   `Conjectures.Cuts.Task62d5ff312e34770dc228a989`), both at cube-root cutoffs
   `U = V = ⌊N ^ (1 / 3)⌋₊` and at the slack-free asymmetric cutoffs
   `U = ⌊N ^ (1 / 4)⌋₊`, `V = ⌊N ^ (11 / 24)⌋₊`.
7. `double_prime_tail_pointwise_bound`, `double_prime_tail_reduction_iff`, and
   `doublePrimeTail_dilated_numerators_inj`: a sharper `U = 1, V = ⌊N ^ (17 / 24)⌋₊`
   hyperbola splitting eliminating the divisor variable `d`, the Moebius function,
   and the divisor bound entirely, reducing the frozen target statement (losslessly,
   as an equivalence) to the pure-prime double sum `doublePrimeTail N` over
   `2 ≤ k ≤ ⌊N ^ (7 / 24)⌋₊` and primes `p > ⌊N ^ (17 / 24)⌋₊` with `k * p ≤ N`,
   restricted to `lowBand N`, with pairwise distinct dilated reduced numerators.
8. `vaughan_triple_vs_double_tail_energy`: unconditional proof that the
   cube-root remaining triple sum and `-doublePrimeTail N` differ by at most
   `N ^ (23 / 12 + δ)` in squared `L^2(band N)` norm.
-/

namespace GoldbachVaughanProgress

open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OAI.Problem337.Vaughan

/-! ## Section 1: Core Definitions, Band Bounds, Divisor Bound, and Large Sieve -/

def band (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)

def reduced (a : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q

noncomputable def expSum (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ range N, c m * Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)

noncomputable def mangoldt (m : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt m : ℝ)

noncomputable def mangoldtSum (N : ℕ) (x : ℝ) : ℂ :=
  expSum N mangoldt x

noncomputable def largeNumCount (N q : ℕ) : ℝ :=
  ∑ r ∈ range q,
    if r.Coprime q ∧ (N : ℝ) ^ (3 / 4 : ℝ) < ‖mangoldtSum N ((r : ℝ) / (q : ℝ))‖
    then (1 : ℝ) else 0

noncomputable def lowBand (N : ℕ) : Finset ℕ :=
  (band N).filter (fun q => largeNumCount N q < (N : ℝ) ^ (11 / 60 : ℝ))

noncomputable def hiBand (N : ℕ) : Finset ℕ :=
  (band N).filter (fun q => (N : ℝ) ^ (11 / 60 : ℝ) ≤ largeNumCount N q)

noncomputable def cubeRootCut (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def cut17_24 (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (17 / 24 : ℝ)⌋₊

noncomputable def cut7_24 (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (7 / 24 : ℝ)⌋₊

noncomputable def primeLambda : ArithmeticFunction ℝ :=
  ⟨fun k => if k.Prime then ArithmeticFunction.vonMangoldt k else 0, by simp⟩

noncomputable def powerLambda : ArithmeticFunction ℝ :=
  ⟨fun k => if k.Prime then 0 else ArithmeticFunction.vonMangoldt k, by simp⟩

noncomputable def vaughanTypeIIWeight (U V : ℕ) : ArithmeticFunction ℝ :=
  typeIICoefficient U * longPart V ArithmeticFunction.vonMangoldt

noncomputable def vaughanTypeIIPrime (U V : ℕ) : ArithmeticFunction ℝ :=
  typeIICoefficient U * longPart V primeLambda

noncomputable def vaughanTypeIIPower (U V : ℕ) : ArithmeticFunction ℝ :=
  typeIICoefficient U * longPart V powerLambda

noncomputable def phaseAt (x : ℝ) (k : ℕ) : ℂ :=
  OAI.Problem337.RealPhase.phase (x * (k : ℝ))

lemma phaseAt_eq_exp (x : ℝ) (k : ℕ) :
    phaseAt x k = Complex.exp (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  unfold phaseAt OAI.Problem337.RealPhase.phase
  congr 1
  push_cast
  ring

lemma norm_phaseAt (x : ℝ) (k : ℕ) : ‖phaseAt x k‖ = 1 :=
  OAI.Problem337.RealPhase.norm_phase _

lemma expSum_eq_weightedSum_range (N : ℕ) (f : ArithmeticFunction ℝ) (x : ℝ) :
    expSum N (fun m => (f m : ℂ)) x =
      weightedSum (Ioc 0 N) (phaseAt x) f - (f N : ℂ) * phaseAt x N := by
  have h1 : expSum N (fun m => (f m : ℂ)) x =
      ∑ m ∈ range N, (f m : ℂ) * phaseAt x m := by
    unfold expSum
    refine sum_congr rfl (fun m _ => ?_)
    rw [phaseAt_eq_exp]
  have h2 : weightedSum (Ioc 0 N) (phaseAt x) f =
      ∑ m ∈ range (N + 1), (f m : ℂ) * phaseAt x m := by
    unfold weightedSum
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp
  rw [h1, h2, sum_range_succ, add_sub_cancel_right]

lemma mangoldtSum_sub_weightedSum_norm (N : ℕ) (x : ℝ) :
    ‖mangoldtSum N x - weightedSum (Ioc 0 N) (phaseAt x) ArithmeticFunction.vonMangoldt‖ ≤
      Real.log N := by
  have heq : mangoldtSum N x - weightedSum (Ioc 0 N) (phaseAt x) ArithmeticFunction.vonMangoldt =
      -((ArithmeticFunction.vonMangoldt N : ℝ) : ℂ) * phaseAt x N := by
    unfold mangoldtSum mangoldt
    rw [expSum_eq_weightedSum_range]
    ring
  rw [heq, norm_mul, norm_neg, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log

lemma band_subset_Icc_one (N : ℕ) : band N ⊆ Icc 1 N.sqrt := by
  intro q hq
  obtain ⟨hI, _, _⟩ := mem_filter.mp hq
  obtain ⟨h2, hsq⟩ := mem_Icc.mp hI
  exact mem_Icc.mpr ⟨by omega, hsq⟩

lemma band_card_le_sqrt (N : ℕ) : ((band N).card : ℝ) ≤ Real.sqrt N := by
  have hc : (band N).card ≤ N.sqrt := by
    calc (band N).card ≤ (Icc 1 N.sqrt).card := card_le_card (band_subset_Icc_one N)
      _ = N.sqrt := by simp
  exact (show ((band N).card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hc).trans
    Real.nat_sqrt_le_real_sqrt

lemma band_mem_bounds {N q : ℕ} (_hN : 2 ≤ N) (hq : q ∈ band N) :
    Nat.Prime q ∧ q ≤ N ∧ (q : ℝ) ≤ Real.sqrt N ∧ (N : ℝ) / q ≤ 2 * Real.sqrt N := by
  obtain ⟨hI, hprime, h4⟩ := mem_filter.mp hq
  obtain ⟨_, hqsqrt⟩ := mem_Icc.mp hI
  have hqN : q ≤ N := hqsqrt.trans (Nat.sqrt_le_self N)
  have hqle : (q : ℝ) ≤ Real.sqrt N :=
    (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hqsqrt).trans Real.nat_sqrt_le_real_sqrt
  have hqr : (0 : ℝ) < q := Nat.cast_pos.2 hprime.pos
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmin : Real.sqrt N ≤ 2 * (q : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hh : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast h4
    nlinarith
  have hdiv : (N : ℝ) / q ≤ 2 * Real.sqrt N := by
    rw [div_le_iff₀ hqr]
    have hm := mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt hNpos] at hm
    linarith
  exact ⟨hprime, hqN, hqle, hdiv⟩

lemma selected_large_sieve (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (c : ℕ → ℂ) :
    (∑ q ∈ band N, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) ≤
      ((Real.pi + 1) * N) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  let numerators (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)
  let denomE (q : ℕ) : ℝ := ∑ b ∈ numerators q, ‖expSum N c ((b : ℝ) / q)‖ ^ 2
  have hphase (k : ℕ) (x : ℝ) : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
  have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt c
  have hfull : (∑ q ∈ Icc 1 N.sqrt, denomE q) ≤
      (Real.pi * N + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    simpa only [denomE, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range, hphase] using hsieve
  have hsqrt : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  calc
    (∑ q ∈ band N, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ q ∈ band N, denomE q := by
          apply sum_le_sum
          intro q hq
          obtain ⟨hlt, hcop⟩ := ha q (mem_filter.mp hq).2.1
          exact single_le_sum (s := numerators q)
            (f := fun b : ℕ => ‖expSum N c ((b : ℝ) / q)‖ ^ 2)
            (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr hlt, hcop⟩)
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, denomE q :=
          sum_le_sum_of_subset_of_nonneg (band_subset_Icc_one N)
            (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ (Real.pi * N + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := hfull
    _ ≤ ((Real.pi + 1) * N) * ∑ m ∈ range N, ‖c m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg (fun _ _ => sq_nonneg _))

lemma selected_large_sieve_Ioc (N : ℕ) (_hN : 2 ≤ N) (a : ℕ → ℕ) (ha : reduced a)
    (f : ArithmeticFunction ℝ) :
    (∑ q ∈ band N, ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) f‖ ^ 2) ≤
      ((Real.pi + 1) * (N + 1)) * ∑ m ∈ Ioc 0 N, (f m) ^ 2 := by
  let c : ℕ → ℂ := fun m => (f m : ℂ)
  let numerators (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)
  let denomE (q : ℕ) : ℝ := ∑ b ∈ numerators q, ‖expSum (N + 1) c ((b : ℝ) / q)‖ ^ 2
  have hphase (k : ℕ) (x : ℝ) : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
  have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 (N + 1) (N + 1).sqrt c
  have hfull : (∑ q ∈ Icc 1 (N + 1).sqrt, denomE q) ≤
      (Real.pi * ((N + 1 : ℕ) : ℝ) + ((N + 1).sqrt : ℝ) ^ 2) *
        ∑ m ∈ range (N + 1), ‖c m‖ ^ 2 := by
    simpa only [denomE, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range, hphase] using hsieve
  have heq_sum (x : ℝ) : weightedSum (Ioc 0 N) (phaseAt x) f = expSum (N + 1) c x := by
    unfold weightedSum expSum c
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
    refine sum_congr rfl (fun m _ => ?_)
    rw [phaseAt_eq_exp]
  have hband_sub : band N ⊆ Icc 1 (N + 1).sqrt := by
    intro q hq
    obtain ⟨hl, hr⟩ := mem_Icc.mp (band_subset_Icc_one N hq)
    exact mem_Icc.mpr ⟨hl, hr.trans (Nat.sqrt_le_sqrt (Nat.le_succ N))⟩
  have hnorm_sum : (∑ m ∈ range (N + 1), ‖c m‖ ^ 2) = ∑ m ∈ Ioc 0 N, (f m) ^ 2 := by
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp only [c, ArithmeticFunction.map_zero, Complex.ofReal_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
    refine sum_congr rfl (fun m _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsqrt : ((N + 1).sqrt : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (N + 1)
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  calc
    (∑ q ∈ band N, ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) f‖ ^ 2)
        = ∑ q ∈ band N, ‖expSum (N + 1) c ((a q : ℝ) / q)‖ ^ 2 := by
          refine sum_congr rfl (fun q _ => by rw [heq_sum])
    _ ≤ ∑ q ∈ band N, denomE q := by
          apply sum_le_sum
          intro q hq
          obtain ⟨hlt, hcop⟩ := ha q (mem_filter.mp hq).2.1
          exact single_le_sum (s := numerators q)
            (f := fun b : ℕ => ‖expSum (N + 1) c ((b : ℝ) / q)‖ ^ 2)
            (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr hlt, hcop⟩)
    _ ≤ ∑ q ∈ Icc 1 (N + 1).sqrt, denomE q :=
          sum_le_sum_of_subset_of_nonneg hband_sub
            (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ (Real.pi * ((N + 1 : ℕ) : ℝ) + ((N + 1).sqrt : ℝ) ^ 2) *
          ∑ m ∈ range (N + 1), ‖c m‖ ^ 2 := hfull
    _ ≤ ((Real.pi + 1) * (N + 1)) * ∑ m ∈ Ioc 0 N, (f m) ^ 2 := by
          rw [hnorm_sum]
          refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg (fun _ _ => sq_nonneg _))
          rw [hcast] at hsqrt ⊢
          linarith

private lemma divisor_prime_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hK : (2 : ℝ) ^ (1 / ε) ≤ K) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hbpos : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity)
              (hK.trans (by exact_mod_cast hpK')) hε.le
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- Elementary divisor bound: for every `ε > 0`, `d(n) ≤ C * n ^ ε` for all `n : ℕ`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp; positivity
  set g : ℕ → ℝ := fun p => if p < K then M else 1
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [g]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro p hp
          exact divisor_prime_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

theorem card_divisors_le_of_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N r : ℕ, r ≤ N → (r.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := card_divisors_le_rpow hε
  refine ⟨C, hC, fun N r hrN => ?_⟩
  exact (h r).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hrN) hε.le) hC.le)

private lemma eventually_const_log_pow_le_rpow (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * (typeIILogScale N) ^ k ≤ (N : ℝ) ^ δ := by
  have hC : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h1 : ∀ᶠ N : ℕ in atTop, Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
    linarith
  have h2 : ∀ᶠ N : ℕ in atTop, typeIILogScale N ≤ 3 * Real.log (N : ℝ) := by
    filter_upwards [h1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with N hN hlog1
    change 1 ≤ Real.log (N : ℝ) at hlog1
    unfold typeIILogScale
    linarith
  have hconst : (0 : ℝ) < 1 / (max C 1 * 3 ^ k) := by positivity
  have hlit := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).comp_tendsto
    tendsto_natCast_atTop_atTop).bound hconst
  filter_upwards [h2, hlit, eventually_ge_atTop (2 : ℕ)] with N hscale hbd hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  dsimp only [Function.comp_apply] at hbd
  rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 k),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le δ)] at hbd
  have hpow : (typeIILogScale N) ^ k ≤ 3 ^ k * (Real.log (N : ℝ)) ^ k := by
    calc (typeIILogScale N) ^ k ≤ (3 * Real.log (N : ℝ)) ^ k :=
          pow_le_pow_left₀ (by linarith [one_le_typeIILogScale N]) hscale k
      _ = 3 ^ k * (Real.log (N : ℝ)) ^ k := mul_pow 3 _ k
  calc C * (typeIILogScale N) ^ k
      ≤ max C 1 * (typeIILogScale N) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg (by linarith [one_le_typeIILogScale N]) k)
    _ ≤ max C 1 * (3 ^ k * (Real.log (N : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hpow hC.le
    _ = (max C 1 * 3 ^ k) * (Real.log (N : ℝ)) ^ k := by ring
    _ ≤ (max C 1 * 3 ^ k) * ((1 / (max C 1 * 3 ^ k)) * (N : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (N : ℝ) ^ δ := by field_simp

/-! ## Section 2: General Vaughan Type I Bounds and Higher-Prime-Power Energy -/

theorem general_typeI_terms_bound (N U V q b : ℕ) (hN : 2 ≤ N) (hq : q ∈ band N)
    (hb : b.Coprime q) (hU : (U : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hV : (V : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hUV : (U : ℝ) * V ≤ (N : ℝ) ^ (17 / 24 : ℝ)) :
    ‖weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) ArithmeticFunction.vonMangoldt -
        weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIWeight U V)‖ ≤
      97 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
  let t : ℝ := (b : ℝ) / q
  let W : ℕ → ℂ := phaseAt t
  let L : ℝ := typeIILogScale N
  let X : ℝ := (N : ℝ) ^ (17 / 24 : ℝ)
  obtain ⟨hprime, hqN, hqmax, hdiv⟩ := band_mem_bounds hN hq
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := one_le_typeIILogScale N
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hroot : Real.sqrt N ≤ X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hht : |t - ((b : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simp [t]
  have h1 := OAI.Problem337.VaughanHyperbolic.first_typeI_normalized_bound
    t (b : ℤ) q hprime.pos hb.isCoprime hht N U (by omega) hqN
  have h2 := OAI.Problem337.VaughanHyperbolic.second_typeI_normalized_bound
    t (b : ℤ) q hprime.pos hb.isCoprime hht N U V (by omega) hqN
  have he1 : (N : ℝ) / q + U + q ≤ 4 * X := by linarith
  have he2 : (N : ℝ) / q + U * V + q ≤ 4 * X := by linarith
  have ha : ‖weightedSum (Ioc 0 N) W
      (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤ 16 * L ^ 2 * (4 * X) :=
    h1.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
  have hc : ‖weightedSum (Ioc 0 N) W (typeICoefficient U V * ζ)‖ ≤ 8 * L ^ 2 * (4 * X) :=
    h2.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
  have hVN : V ≤ N := by
    have hVle : (V : ℝ) ≤ N := hV.trans ((Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num : (17 / 24 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast hVle
  have hv : ‖weightedSum (Ioc 0 N) W (shortPart V ArithmeticFunction.vonMangoldt)‖ ≤ X * L ^ 2 := by
    apply (norm_short_vonMangoldt_sum_le N V W (fun k _ => by rw [norm_phaseAt])).trans
    exact mul_le_mul hV ((log_nat_le_typeIILogScale N V hVN).trans hLsq)
      (Real.log_natCast_nonneg _) (by positivity)
  have hsplit : weightedSum (Ioc 0 N) W ArithmeticFunction.vonMangoldt -
      weightedSum (Ioc 0 N) W (vaughanTypeIIWeight U V) =
      weightedSum (Ioc 0 N) W (shortPart V ArithmeticFunction.vonMangoldt) +
        weightedSum (Ioc 0 N) W (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) -
        weightedSum (Ioc 0 N) W (typeICoefficient U V * ζ) := by
    rw [weighted_identity _ _ U V]
    unfold vaughanTypeIIWeight
    ring
  rw [hsplit]
  calc
    _ ≤ X * L ^ 2 + 16 * L ^ 2 * (4 * X) + 8 * L ^ 2 * (4 * X) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv ha)) hc)
    _ = 97 * L ^ 2 * X := by ring

/-- Pointwise bound on the difference between `mangoldtSum N` and the Vaughan Type II sum. -/
theorem mangoldtSum_sub_typeII_bound (N U V q b : ℕ) (hN : 2 ≤ N) (hq : q ∈ band N)
    (hb : b.Coprime q) (hU : (U : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hV : (V : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hUV : (U : ℝ) * V ≤ (N : ℝ) ^ (17 / 24 : ℝ)) :
    ‖mangoldtSum N ((b : ℝ) / q) -
        weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIWeight U V)‖ ≤
      98 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ typeIILogScale N := one_le_typeIILogScale N
  have hlog : Real.log (N : ℝ) ≤ (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ typeIILogScale N := log_nat_le_typeIILogScale N N le_rfl
    have h2 : typeIILogScale N ≤ (typeIILogScale N) ^ 2 := by nlinarith
    have h3 : 1 ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    calc Real.log (N : ℝ) ≤ (typeIILogScale N) ^ 2 := h1.trans h2
      _ = (typeIILogScale N) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have htri : mangoldtSum N ((b : ℝ) / q) -
      weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIWeight U V) =
      (mangoldtSum N ((b : ℝ) / q) -
        weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) ArithmeticFunction.vonMangoldt) +
      (weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) ArithmeticFunction.vonMangoldt -
        weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIWeight U V)) := by ring
  rw [htri]
  have hA := mangoldtSum_sub_weightedSum_norm N ((b : ℝ) / q)
  have hB := general_typeI_terms_bound N U V q b hN hq hb hU hV hUV
  have := (norm_add_le _ _).trans (add_le_add hA hB)
  linarith

/-- Support of integers divisible by a square of root strictly exceeding `D`. -/
def largeSquareSupport (N D : ℕ) : Finset ℕ := by
  classical
  exact (Ioc D N).biUnion (fun d => (range (N + 1)).filter (fun k => k ≠ 0 ∧ d ^ 2 ∣ k))

theorem large_square_support_card (N D : ℕ) (hD : 0 < D) (hDN : D ≤ N) :
    ((largeSquareSupport N D).card : ℝ) ≤ (N : ℝ) / D := by
  classical
  have hc := card_biUnion_le (s := Ioc D N)
    (t := fun d => (range (N + 1)).filter (fun k => k ≠ 0 ∧ d ^ 2 ∣ k))
  simp_rw [Nat.card_multiples'] at hc
  calc
    ((largeSquareSupport N D).card : ℝ) ≤ ∑ d ∈ Ioc D N, ((N / d ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ d ∈ Ioc D N, (N : ℝ) / (d : ℝ) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hdpos := hD.trans (mem_Ioc.mp hd).1
      exact (le_div_iff₀ (by positivity : 0 < (d : ℝ) ^ 2)).2 (by
        exact_mod_cast Nat.div_mul_le_self N (d ^ 2))
    _ = (N : ℝ) * ∑ d ∈ Ioc D N, ((d : ℝ) ^ 2)⁻¹ := by
      simp only [mul_sum, div_eq_mul_inv]
    _ ≤ (N : ℝ) / D := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hD.ne' hDN).trans (sub_le_self _ (by positivity))

private lemma prime_power_large_square {k V D : ℕ} (hD : D ^ 3 ≤ V)
    (hk : IsPrimePow k) (hn : ¬k.Prime) (hV : V < k) :
    ∃ d : ℕ, D < d ∧ d ^ 2 ∣ k := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_def k).mp hk
  have hp' := Nat.prime_iff.mpr hp
  have ha2 : 2 ≤ a := by
    by_contra! he
    have hr : a = 1 := by omega
    exact hn (by simpa only [hr, pow_one] using hp')
  let d := p ^ (a / 2)
  have hd : d ^ 2 ∣ p ^ a := by
    change (p ^ (a / 2)) ^ 2 ∣ p ^ a
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hlarge : D < d := by
    by_contra! h
    have hd0 : p ^ a ≤ d ^ 3 := by
      change p ^ a ≤ (p ^ (a / 2)) ^ 3
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp'.pos (by omega)
    exact not_le_of_gt hV (hd0.trans ((Nat.pow_le_pow_left h 3).trans hD))
  exact ⟨d, hlarge, hd⟩

theorem vaughan_long_pp_support_general (N U V D k : ℕ) (hD : D ^ 3 ≤ V) (hk : k ≤ N)
    (hnot : k ∉ largeSquareSupport N D) :
    vaughanTypeIIPower U V k = 0 := by
  unfold vaughanTypeIIPower
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  have hprod := Nat.mem_divisorsAntidiagonal.mp hx
  have hg : longPart V powerLambda x.2 = 0 := by
    by_cases hv : V < x.2
    · rw [longPart, ArithmeticFunction.coe_mk, ite_eq_left hv]
      change (if x.2.Prime then 0 else ArithmeticFunction.vonMangoldt x.2) = 0
      by_cases hp : x.2.Prime
      · simp [hp]
      · rw [ite_eq_right hp]
        by_contra! hz
        obtain ⟨d, hdD, hd⟩ := prime_power_large_square hD
          (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz) hp hv
        have hxk : x.2 ∣ k := ⟨x.1, by rw [mul_comm]; exact hprod.1.symm⟩
        have hdk : d ^ 2 ∣ k := hd.trans hxk
        have hd2 : d ^ 2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod.2) hdk
        have hdN : d ≤ N := by
          apply le_trans _ (hd2.trans hk)
          have hdn : 1 ≤ d := by omega
          nlinarith only [mul_le_mul_of_nonneg_right hdn (Nat.zero_le d)]
        exact hnot (mem_biUnion.mpr ⟨d, mem_Ioc.mpr ⟨hdD, hdN⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), hprod.2, hdk⟩⟩)
    · simp [longPart, hv]
  rw [hg, mul_zero]

lemma abs_vaughanTypeIIPower_le (U V k : ℕ) :
    |vaughanTypeIIPower U V k| ≤ (k.divisors.card : ℝ) * Real.log k := by
  unfold vaughanTypeIIPower
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ k.divisorsAntidiagonal, typeIICoefficient U x.1 * longPart V powerLambda x.2|
      ≤ ∑ x ∈ k.divisorsAntidiagonal, |typeIICoefficient U x.1 * longPart V powerLambda x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ k.divisorsAntidiagonal, (k.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt x.2 := by
        apply sum_le_sum
        intro x hx
        have hprod := Nat.mem_divisorsAntidiagonal.mp hx
        have hsub : x.1.divisors ⊆ k.divisors :=
          Nat.divisors_subset_of_dvd hprod.2 ⟨x.2, hprod.1.symm⟩
        have hcard : (x.1.divisors.card : ℝ) ≤ (k.divisors.card : ℝ) := by
          exact_mod_cast card_le_card hsub
        have h1 : |typeIICoefficient U x.1| ≤ (k.divisors.card : ℝ) :=
          (abs_typeIICoefficient_le_divisors_card U x.1).trans hcard
        have h2 : |longPart V powerLambda x.2| ≤ ArithmeticFunction.vonMangoldt x.2 := by
          apply (abs_longPart_le V powerLambda x.2).trans
          change |if x.2.Prime then 0 else ArithmeticFunction.vonMangoldt x.2| ≤ _
          split_ifs
          · simp [ArithmeticFunction.vonMangoldt_nonneg]
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (k.divisors.card : ℝ) * ∑ x ∈ k.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
        rw [mul_sum]
    _ = (k.divisors.card : ℝ) * Real.log k := by
        congr 1
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [← ArithmeticFunction.vonMangoldt_sum (n := k)]
          refine sum_nbij' (fun x => x.2) (fun d => (k / d, d)) ?_ ?_ ?_ ?_ ?_
          · intro x hx
            obtain ⟨hmul, hk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hmul.symm⟩, hk⟩
          · intro d hd
            obtain ⟨hdvd, hk⟩ := Nat.mem_divisors.mp hd
            exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdvd, hk⟩
          · intro x hx
            obtain ⟨hmul, hk⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            have hx2 : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => hk (by rw [h0, mul_zero] at hmul; exact hmul.symm))
            ext
            · dsimp
              rw [← hmul, Nat.mul_div_cancel _ hx2]
            · rfl
          · intro d _
            rfl
          · intro _ _
            rfl

/-- General energy bound for the higher-prime-power part of the Vaughan Type II sum. -/
theorem vaughan_typeII_power_energy_le (N U V D : ℕ) (hN : 2 ≤ N)
    (hDpos : 0 < D) (hDN : D ≤ N) (hD3 : D ^ 3 ≤ V)
    (a : ℕ → ℕ) (ha : reduced a) (B : ℝ) (hB : 0 ≤ B)
    (hdiv : ∀ k ≤ N, (k.divisors.card : ℝ) ≤ B) :
    (∑ q ∈ band N, ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower U V)‖ ^ 2) ≤
      ((Real.pi + 1) * (N + 1)) * ((N : ℝ) / D * (B * Real.log N) ^ 2) := by
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hl2 : (∑ k ∈ Ioc 0 N, (vaughanTypeIIPower U V k) ^ 2) ≤
      (N : ℝ) / D * (B * Real.log N) ^ 2 := by
    let S := (Ioc 0 N).filter (fun k => k ∈ largeSquareSupport N D)
    have hcard : (S.card : ℝ) ≤ (N : ℝ) / D :=
      (show (S.card : ℝ) ≤ ((largeSquareSupport N D).card : ℝ) by
        exact_mod_cast card_le_card (fun k hk => (mem_filter.mp hk).2)).trans
        (large_square_support_card N D hDpos hDN)
    calc (∑ k ∈ Ioc 0 N, (vaughanTypeIIPower U V k) ^ 2)
        = ∑ k ∈ S, (vaughanTypeIIPower U V k) ^ 2 := by
          symm
          apply sum_subset (filter_subset _ _)
          intro k hk hnot
          have hnotS : k ∉ largeSquareSupport N D := by
            intro hmem
            exact hnot (mem_filter.mpr ⟨hk, hmem⟩)
          rw [vaughan_long_pp_support_general N U V D k hD3 (mem_Ioc.mp hk).2 hnotS,
            zero_pow (by decide : 2 ≠ 0)]
      _ ≤ ∑ _k ∈ S, (B * Real.log N) ^ 2 := by
          apply sum_le_sum
          intro k hk
          have hkI := (mem_filter.mp hk).1
          obtain ⟨hk0, hkN⟩ := mem_Ioc.mp hkI
          rw [← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _) _ 2
          calc |vaughanTypeIIPower U V k| ≤ (k.divisors.card : ℝ) * Real.log k :=
                abs_vaughanTypeIIPower_le U V k
            _ ≤ B * Real.log N := mul_le_mul (hdiv k hkN)
                (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hkN))
                (Real.log_natCast_nonneg k) hB
      _ = (S.card : ℝ) * (B * Real.log N) ^ 2 := by simp
      _ ≤ (N : ℝ) / D * (B * Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  exact (selected_large_sieve_Ioc N hN a ha (vaughanTypeIIPower U V)).trans
    (mul_le_mul_of_nonneg_left hl2 (by positivity))

/-- For cube-root cutoffs `U = V = ⌊N ^ (1 / 3)⌋₊`, the higher prime powers in the
Type II convolution contribute at most `N ^ (17 / 9 + δ)` in quadratic mean over `band N`,
strictly below the `23 / 12` target (`17 / 9 = 68 / 36 < 69 / 36 = 23 / 12`). -/
theorem cube_typeII_power_energy_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N,
        ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q))
          (vaughanTypeIIPower (cubeRootCut N) (cubeRootCut N))‖ ^ 2) ≤
        (N : ℝ) ^ ((17 : ℝ) / 9 + δ) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_of_le (show (0 : ℝ) < δ / 4 by positivity)
  have hlog := eventually_const_log_pow_le_rpow (4 * (Real.pi + 1) * C ^ 2) 2
    (show (0 : ℝ) < δ / 2 by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlog
  refine ⟨max K 512, ?_⟩
  intro N hN hN2 a ha
  have hN512 : 512 ≤ N := (le_max_right K 512).trans hN
  have hNK : K ≤ N := (le_max_left K 512).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let D : ℕ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
  have h2le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
    have h512 : (512 : ℝ) ≤ N := by exact_mod_cast hN512
    calc (2 : ℝ) = ((2 : ℝ) ^ (9 : ℕ)) ^ (1 / 9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ = (512 : ℝ) ^ (1 / 9 : ℝ) := by norm_num
      _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) := Real.rpow_le_rpow (by positivity) h512 (by norm_num)
  have hDge : (N : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ D := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 9 : ℝ))
    linarith
  have hDpos : 0 < D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hDN : D ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 9 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hD3 : D ^ 3 ≤ cubeRootCut N := by
    apply Nat.le_floor
    have hDle : (D : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le (by positivity)
    calc ((D ^ 3 : ℕ) : ℝ) = (D : ℝ) ^ 3 := by push_cast; rfl
      _ ≤ ((N : ℝ) ^ (1 / 9 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDle 3
      _ = (N : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul_natCast hNpos.le]; norm_num
  have hbase := vaughan_typeII_power_energy_le N (cubeRootCut N) (cubeRootCut N) D hN2
    hDpos hDN hD3 a ha (C * (N : ℝ) ^ (δ / 4)) (by positivity) (hdiv N)
  have hNplus : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
  have hdivD : (N : ℝ) / D ≤ 2 * (N : ℝ) ^ (8 / 9 : ℝ) := by
    rw [div_le_iff₀ (show (0 : ℝ) < D by exact_mod_cast hDpos)]
    have hm : (N : ℝ) ^ (8 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hDge (Real.rpow_nonneg hNpos.le (8 / 9 : ℝ))]
  have hlogN : Real.log (N : ℝ) ≤ typeIILogScale N := log_nat_le_typeIILogScale N N le_rfl
  have hlogSq : (Real.log (N : ℝ)) ^ 2 ≤ (typeIILogScale N) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hN1) hlogN 2
  have hK' := hK N hNK
  have hexp : (N : ℝ) * (N : ℝ) ^ (8 / 9 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2 * (N : ℝ) ^ (δ / 2) =
      (N : ℝ) ^ ((17 : ℝ) / 9 + δ) := by
    rw [← Real.rpow_mul_natCast hNpos.le]
    conv_lhs =>
      lhs; lhs; lhs
      rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  calc
    (∑ q ∈ band N,
      ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q))
        (vaughanTypeIIPower (cubeRootCut N) (cubeRootCut N))‖ ^ 2)
        ≤ ((Real.pi + 1) * (N + 1)) * ((N : ℝ) / D * (C * (N : ℝ) ^ (δ / 4) * Real.log N) ^ 2) := hbase
    _ ≤ ((Real.pi + 1) * (2 * N)) *
          (2 * (N : ℝ) ^ (8 / 9 : ℝ) * (C ^ 2 * ((N : ℝ) ^ (δ / 4)) ^ 2 * (typeIILogScale N) ^ 2)) := by
          have hsq : (C * (N : ℝ) ^ (δ / 4) * Real.log N) ^ 2 ≤
              C ^ 2 * ((N : ℝ) ^ (δ / 4)) ^ 2 * (typeIILogScale N) ^ 2 := by
            rw [mul_pow, mul_pow]
            exact mul_le_mul_of_nonneg_left hlogSq (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hNplus (by positivity))
            (mul_le_mul hdivD hsq (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (4 * (Real.pi + 1) * C ^ 2 * (typeIILogScale N) ^ 2) *
          ((N : ℝ) * (N : ℝ) ^ (8 / 9 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2) := by ring
    _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) * (N : ℝ) ^ (8 / 9 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2) :=
          mul_le_mul_of_nonneg_right hK' (by positivity)
    _ = (N : ℝ) * (N : ℝ) ^ (8 / 9 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2 * (N : ℝ) ^ (δ / 2) := by ring
    _ = (N : ℝ) ^ ((17 : ℝ) / 9 + δ) := hexp

/-- For general cutoffs with `N ^ (1 / 4) ≤ V`, higher prime powers in Type II still fit
strictly inside the `23 / 12 + δ` quadratic-mean budget. -/
theorem general_typeII_power_energy_eventually (U V : ℕ → ℕ)
    (hVlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 : ℝ) ≤ (V N : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N,
        ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q))
          (vaughanTypeIIPower (U N) (V N))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_of_le (show (0 : ℝ) < δ / 4 by positivity)
  have hlog := eventually_const_log_pow_le_rpow (4 * (Real.pi + 1) * C ^ 2) 2
    (show (0 : ℝ) < δ / 2 by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlog.and hVlow)
  refine ⟨max K 4096, ?_⟩
  intro N hN hN2 a ha
  have hN4096 : 4096 ≤ N := (le_max_right K 4096).trans hN
  obtain ⟨hKlog, hVN⟩ := hK N ((le_max_left K 4096).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let D : ℕ := ⌊(N : ℝ) ^ (1 / 12 : ℝ)⌋₊
  have h2le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have h4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
    calc (2 : ℝ) = ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ = (4096 : ℝ) ^ (1 / 12 : ℝ) := by norm_num
      _ ≤ (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) h4096 (by norm_num)
  have hDge : (N : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ D := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 12 : ℝ))
    linarith
  have hDpos : 0 < D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hDN : D ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 12 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hD3 : D ^ 3 ≤ V N := by
    have hDle : (D : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := Nat.floor_le (by positivity)
    have hreal : ((D ^ 3 : ℕ) : ℝ) ≤ (V N : ℝ) := by
      calc ((D ^ 3 : ℕ) : ℝ) = (D : ℝ) ^ 3 := by push_cast; rfl
        _ ≤ ((N : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDle 3
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul_natCast hNpos.le]; norm_num
        _ ≤ (V N : ℝ) := hVN
    exact_mod_cast hreal
  have hbase := vaughan_typeII_power_energy_le N (U N) (V N) D hN2
    hDpos hDN hD3 a ha (C * (N : ℝ) ^ (δ / 4)) (by positivity) (hdiv N)
  have hNplus : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
  have hdivD : (N : ℝ) / D ≤ 2 * (N : ℝ) ^ (11 / 12 : ℝ) := by
    rw [div_le_iff₀ (show (0 : ℝ) < D by exact_mod_cast hDpos)]
    have hm : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hDge (Real.rpow_nonneg hNpos.le (11 / 12 : ℝ))]
  have hlogSq : (Real.log (N : ℝ)) ^ 2 ≤ (typeIILogScale N) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hN1) (log_nat_le_typeIILogScale N N le_rfl) 2
  have hexp : (N : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2 * (N : ℝ) ^ (δ / 2) =
      (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [← Real.rpow_mul_natCast hNpos.le]
    conv_lhs =>
      lhs; lhs; lhs
      rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  calc
    (∑ q ∈ band N,
      ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower (U N) (V N))‖ ^ 2)
        ≤ ((Real.pi + 1) * (N + 1)) * ((N : ℝ) / D * (C * (N : ℝ) ^ (δ / 4) * Real.log N) ^ 2) := hbase
    _ ≤ ((Real.pi + 1) * (2 * N)) *
          (2 * (N : ℝ) ^ (11 / 12 : ℝ) * (C ^ 2 * ((N : ℝ) ^ (δ / 4)) ^ 2 * (typeIILogScale N) ^ 2)) := by
          have hsq : (C * (N : ℝ) ^ (δ / 4) * Real.log N) ^ 2 ≤
              C ^ 2 * ((N : ℝ) ^ (δ / 4)) ^ 2 * (typeIILogScale N) ^ 2 := by
            rw [mul_pow, mul_pow]
            exact mul_le_mul_of_nonneg_left hlogSq (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hNplus (by positivity))
            (mul_le_mul hdivD hsq (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (4 * (Real.pi + 1) * C ^ 2 * (typeIILogScale N) ^ 2) *
          ((N : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2) := by ring
    _ ≤ (N : ℝ) ^ (δ / 2) * ((N : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2) :=
          mul_le_mul_of_nonneg_right hKlog (by positivity)
    _ = (N : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ) * ((N : ℝ) ^ (δ / 4)) ^ 2 * (N : ℝ) ^ (δ / 2) := by ring
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp

/-! ## Section 3: Exact Vaughan Prime Type II Splitting & Short-Divisor Square-Sum Bound -/

theorem typeII_eq_neg_short_moebius_sum (U m : ℕ) (hm : m ≠ 1) :
    typeIICoefficient U m = -∑ d ∈ m.divisors, shortPart U (μ : ArithmeticFunction ℝ) d := by
  rw [typeIICoefficient, longPart_eq_sub_shortPart, sub_mul,
    ArithmeticFunction.coe_moebius_mul_coe_zeta]
  change (1 : ArithmeticFunction ℝ) m - (shortPart U (μ : ArithmeticFunction ℝ) * ζ) m = _
  rw [ArithmeticFunction.one_apply_ne hm, zero_sub, ArithmeticFunction.coe_mul_zeta_apply]

noncomputable def divisorPrimeCoeff (U V r d : ℕ) : ℂ :=
  if d ≤ U ∧ V < r / d ∧ (r / d).Prime then
    -((μ d : ℝ) : ℂ) * (Real.log (r / d : ℕ) : ℂ) else 0

/-- Portion of the expanded prime Type II sum with `r = d * p ≤ min A N`. -/
noncomputable def shortDivisorPrimePartUV (U V N A : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ Ioc 0 (min A N), ∑ d ∈ r.divisors,
    divisorPrimeCoeff U V r d *
      ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))

/-- Remaining open portion of the expanded prime Type II sum with `min A N < r = d * p ≤ N`. -/
noncomputable def longDivisorPrimePartUV (U V N A : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ Ioc (min A N) N, ∑ d ∈ r.divisors,
    divisorPrimeCoeff U V r d *
      ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))

/-- Exact splitting of `vaughanTypeIIWeight` into prime and higher-prime-power parts. -/
theorem vaughanTypeIIWeight_eq_prime_add_power (U V : ℕ) :
    vaughanTypeIIWeight U V = vaughanTypeIIPrime U V + vaughanTypeIIPower U V := by
  unfold vaughanTypeIIWeight vaughanTypeIIPrime vaughanTypeIIPower
  rw [← mul_add]
  congr 1
  ext k
  change longPart V ArithmeticFunction.vonMangoldt k =
    longPart V primeLambda k + longPart V powerLambda k
  unfold longPart primeLambda powerLambda
  simp only [ArithmeticFunction.coe_mk]
  by_cases hk : V < k
  · simp only [hk, ite_true]
    by_cases hp : k.Prime <;> simp [hp]
  · simp [hk]

/-- Exact algebraic identity grouping the prime Vaughan Type II sum by `r = d * p`
and splitting at `min A N`. -/
theorem vaughan_prime_typeII_split (U V N A : ℕ) (hU : 1 ≤ U) (α : ℝ) :
    weightedSum (Ioc 0 N) (phaseAt α) (vaughanTypeIIPrime U V) =
      shortDivisorPrimePartUV U V N A α + longDivisorPrimePartUV U V N A α := by
  classical
  let T : Finset (ℕ × ℕ × ℕ) :=
    ((Ioc 0 N) ×ˢ (Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun t =>
      t.1 ≤ U ∧ V < t.2.1 ∧ t.2.1.Prime ∧ U < t.1 * t.2.2 ∧ t.1 * t.2.1 * t.2.2 ≤ N)
  let F : ℕ × ℕ × ℕ → ℂ := fun t =>
    -((μ t.1 : ℝ) : ℂ) * (Real.log (t.2.1 : ℕ) : ℂ) *
      OAI.Problem337.RealPhase.phase (α * (t.1 * t.2.1 * t.2.2 : ℕ))
  -- Step 1: LHS equals sum over T.
  have hLHS : weightedSum (Ioc 0 N) (phaseAt α) (vaughanTypeIIPrime U V) = ∑ t ∈ T, F t := by
    unfold vaughanTypeIIPrime
    rw [weightedSum_mul]
    let S₁ : Finset (ℕ × ℕ × ℕ) :=
      ((Ioc 0 N) ×ˢ (Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun s =>
        U < s.1 ∧ s.2.1 ∈ s.1.divisors ∧ s.2.1 ≤ U ∧ s.2.2 ≤ N / s.1 ∧
          V < s.2.2 ∧ s.2.2.Prime)
    have hL1 :
        (∑ m ∈ Ioc 0 N, (typeIICoefficient U m : ℂ) *
          ∑ p ∈ Ioc 0 (N / m), (longPart V primeLambda p : ℂ) * phaseAt α (m * p)) =
        ∑ s ∈ S₁, -((μ s.2.1 : ℝ) : ℂ) * (Real.log (s.2.2 : ℕ) : ℂ) *
          OAI.Problem337.RealPhase.phase (α * (s.1 * s.2.2 : ℕ)) := by
      have hterm (m : ℕ) (hm : m ∈ Ioc 0 N) :
          (typeIICoefficient U m : ℂ) *
            (∑ p ∈ Ioc 0 (N / m), (longPart V primeLambda p : ℂ) * phaseAt α (m * p)) =
          ∑ d ∈ Ioc 0 N, ∑ p ∈ Ioc 0 N,
            if U < m ∧ d ∈ m.divisors ∧ d ≤ U ∧ p ≤ N / m ∧ V < p ∧ p.Prime then
              -((μ d : ℝ) : ℂ) * (Real.log (p : ℕ) : ℂ) *
                OAI.Problem337.RealPhase.phase (α * (m * p : ℕ))
            else 0 := by
        by_cases hmU : U < m
        · have hm1 : m ≠ 1 := by omega
          have htype : (typeIICoefficient U m : ℂ) =
              ∑ d ∈ Ioc 0 N, if d ∈ m.divisors ∧ d ≤ U then -((μ d : ℝ) : ℂ) else 0 := by
            rw [typeII_eq_neg_short_moebius_sum U m hm1]
            push_cast
            rw [← sum_neg_distrib]
            have hsub : m.divisors ⊆ Ioc 0 N := by
              intro d hd
              exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
                (Nat.divisor_le hd).trans (mem_Ioc.mp hm).2⟩
            rw [← sum_subset hsub (fun d _ hnot => by simp [hnot])]
            refine sum_congr rfl (fun d hd => ?_)
            by_cases hdU : d ≤ U
            · simp [shortPart, hd, hdU]
            · simp [shortPart, hd, hdU]
          have hinner :
              (∑ p ∈ Ioc 0 (N / m), (longPart V primeLambda p : ℂ) * phaseAt α (m * p)) =
              ∑ p ∈ Ioc 0 N, if p ≤ N / m ∧ V < p ∧ p.Prime then
                (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (m * p : ℕ))
              else 0 := by
            have hsub : Ioc 0 (N / m) ⊆ Ioc 0 N := by
              intro p hp
              exact mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2.trans (Nat.div_le_self N m)⟩
            rw [← sum_subset hsub (fun p hp hnot => by
              have hgt : ¬ p ≤ N / m := fun hle => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, hle⟩)
              simp [hgt])]
            refine sum_congr rfl (fun p hp => ?_)
            have hpdiv : p ≤ N / m := (mem_Ioc.mp hp).2
            by_cases hvp : V < p ∧ p.Prime
            · simp only [hpdiv, hvp.1, hvp.2, and_self, ite_true, longPart, primeLambda,
                ArithmeticFunction.coe_mk, ArithmeticFunction.vonMangoldt_apply_prime hvp.2,
                phaseAt, Nat.cast_mul]
            · rw [ite_eq_right (by tauto)]
              unfold longPart primeLambda
              simp only [ArithmeticFunction.coe_mk]
              by_cases hv : V < p
              · have hnp : ¬ p.Prime := fun hp' => hvp ⟨hv, hp'⟩
                simp [hv, hnp]
              · simp [hv]
          rw [htype, hinner, sum_mul]
          refine sum_congr rfl (fun d _ => ?_)
          rw [mul_sum]
          refine sum_congr rfl (fun p _ => ?_)
          by_cases hd : d ∈ m.divisors ∧ d ≤ U <;> by_cases hp : p ≤ N / m ∧ V < p ∧ p.Prime
          · simp only [hmU, hd.1, hd.2, hp.1, hp.2.1, hp.2.2, and_self, ite_true]
            ring
          · rw [ite_eq_left hd, ite_eq_right hp, mul_zero, ite_eq_right (by tauto)]
          · rw [ite_eq_right hd, ite_eq_left hp, zero_mul, ite_eq_right (by tauto)]
          · rw [ite_eq_right hd, ite_eq_right hp, zero_mul, ite_eq_right (by tauto)]
        · have hle : m ≤ U := not_lt.mp hmU
          rw [typeIICoefficient_eq_zero U m hle, Complex.ofReal_zero, zero_mul]
          symm
          exact sum_eq_zero (fun d _ => sum_eq_zero (fun p _ => ite_eq_right (by tauto)))
      rw [sum_congr rfl hterm]
      simp only [S₁, sum_filter, ← sum_product']
    rw [hL1]
    refine sum_nbij' (fun s => (s.2.1, s.2.2, s.1 / s.2.1))
      (fun t => (t.1 * t.2.2, t.1, t.2.1)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hprod, hmU, hdm, hdU, hpN, hVp, hpp⟩ := mem_filter.mp hs
      obtain ⟨hmI, h2⟩ := mem_product.mp hprod
      obtain ⟨hdI, hpI⟩ := mem_product.mp h2
      have hmpos := (mem_Ioc.mp hmI).1
      have hmN := (mem_Ioc.mp hmI).2
      have hdpos := (mem_Ioc.mp hdI).1
      have hdv : s.2.1 ∣ s.1 := Nat.dvd_of_mem_divisors hdm
      have hmul : s.2.1 * (s.1 / s.2.1) = s.1 := Nat.mul_div_cancel' hdv
      have hkpos : 0 < s.1 / s.2.1 := Nat.div_pos (Nat.divisor_le hdm) hdpos
      have hkN : s.1 / s.2.1 ≤ N := (Nat.div_le_self s.1 s.2.1).trans hmN
      have hmpN : s.1 * s.2.2 ≤ N := by
        have := (Nat.le_div_iff_mul_le hmpos).mp hpN
        rwa [mul_comm] at this
      have hdpk : s.2.1 * s.2.2 * (s.1 / s.2.1) ≤ N := by
        calc s.2.1 * s.2.2 * (s.1 / s.2.1) = (s.2.1 * (s.1 / s.2.1)) * s.2.2 := by ring
          _ = s.1 * s.2.2 := by rw [hmul]
          _ ≤ N := hmpN
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hdI, mem_product.mpr ⟨hpI, mem_Ioc.mpr ⟨hkpos, hkN⟩⟩⟩,
        hdU, hVp, hpp, by rwa [hmul], hdpk⟩
    · intro t ht
      obtain ⟨hprod, hdU, hVp, hpp, hUdk, hdpk⟩ := mem_filter.mp ht
      obtain ⟨hdI, hpI, hkI⟩ := by
        obtain ⟨h1, h2⟩ := mem_product.mp hprod
        obtain ⟨h21, h22⟩ := mem_product.mp h2
        exact And.intro h1 (And.intro h21 h22)
      have hdpos := (mem_Ioc.mp hdI).1
      have hppos := (mem_Ioc.mp hpI).1
      have hkpos := (mem_Ioc.mp hkI).1
      have hmpos : 0 < t.1 * t.2.2 := Nat.mul_pos hdpos hkpos
      have hmN : t.1 * t.2.2 ≤ N := by
        calc t.1 * t.2.2 ≤ t.1 * t.2.2 * t.2.1 := Nat.le_mul_of_pos_right _ hppos
          _ = t.1 * t.2.1 * t.2.2 := by ring
          _ ≤ N := hdpk
      have hdm : t.1 ∈ (t.1 * t.2.2).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hmpos.ne'⟩
      have hpN : t.2.1 ≤ N / (t.1 * t.2.2) := by
        apply (Nat.le_div_iff_mul_le hmpos).mpr
        calc t.2.1 * (t.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := by ring
          _ ≤ N := hdpk
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hmpos, hmN⟩, mem_product.mpr ⟨hdI, hpI⟩⟩,
        hUdk, hdm, hdU, hpN, hVp, hpp⟩
    · intro s hs
      obtain ⟨_, _, hdm, _, _, _, _⟩ := mem_filter.mp hs
      ext <;> dsimp
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdm)
    · intro t ht
      obtain ⟨hprod, _, _, _, _, _⟩ := mem_filter.mp ht
      have hdpos := (mem_Ioc.mp (mem_product.mp hprod).1).1
      ext <;> dsimp
      exact Nat.mul_div_cancel_left t.2.2 hdpos
    · intro s hs
      obtain ⟨_, _, hdm, _, _, _, _⟩ := mem_filter.mp hs
      have hmul : s.2.1 * (s.1 / s.2.1) = s.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdm)
      dsimp only [F]
      congr 2
      have hnat : s.1 * s.2.2 = s.2.1 * s.2.2 * (s.1 / s.2.1) := by
        calc s.1 * s.2.2 = (s.2.1 * (s.1 / s.2.1)) * s.2.2 := by rw [hmul]
          _ = s.2.1 * s.2.2 * (s.1 / s.2.1) := by ring
      rw [hnat]
  -- Step 2: RHS equals sum over T.
  have hRHS : shortDivisorPrimePartUV U V N A α + longDivisorPrimePartUV U V N A α =
      ∑ t ∈ T, F t := by
    have hmerge :
        shortDivisorPrimePartUV U V N A α + longDivisorPrimePartUV U V N A α =
        ∑ r ∈ Ioc 0 N, ∑ d ∈ r.divisors,
          divisorPrimeCoeff U V r d *
            ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ)) := by
      unfold shortDivisorPrimePartUV longDivisorPrimePartUV
      exact sum_Ioc_consecutive _ (Nat.zero_le (min A N)) (min_le_right A N)
    rw [hmerge]
    let S₂ : Finset (ℕ × ℕ × ℕ) :=
      ((Ioc 0 N) ×ˢ (Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun s =>
        s.2.1 ∈ s.1.divisors ∧ s.2.1 ≤ U ∧ V < s.1 / s.2.1 ∧ (s.1 / s.2.1).Prime ∧
          U / s.2.1 < s.2.2 ∧ s.2.2 ≤ N / s.1)
    have hR1 :
        (∑ r ∈ Ioc 0 N, ∑ d ∈ r.divisors,
          divisorPrimeCoeff U V r d *
            ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))) =
        ∑ s ∈ S₂, -((μ s.2.1 : ℝ) : ℂ) * (Real.log (s.1 / s.2.1 : ℕ) : ℂ) *
          OAI.Problem337.RealPhase.phase (α * (s.1 * s.2.2 : ℕ)) := by
      have hterm (r : ℕ) (hr : r ∈ Ioc 0 N) :
          (∑ d ∈ r.divisors, divisorPrimeCoeff U V r d *
            ∑ k ∈ Ioc (U / d) (N / r), OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))) =
          ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N,
            if d ∈ r.divisors ∧ d ≤ U ∧ V < r / d ∧ (r / d).Prime ∧
                U / d < k ∧ k ≤ N / r then
              -((μ d : ℝ) : ℂ) * (Real.log (r / d : ℕ) : ℂ) *
                OAI.Problem337.RealPhase.phase (α * (r * k : ℕ))
            else 0 := by
        have hsub : r.divisors ⊆ Ioc 0 N := by
          intro d hd
          exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
            (Nat.divisor_le hd).trans (mem_Ioc.mp hr).2⟩
        rw [← sum_subset hsub (fun d _ hnot =>
          sum_eq_zero (fun k _ => ite_eq_right (by tauto)))]
        refine sum_congr rfl (fun d hd => ?_)
        rw [mul_sum]
        have hksub : Ioc (U / d) (N / r) ⊆ Ioc 0 N := by
          intro k hk
          obtain ⟨hl, hrk⟩ := mem_Ioc.mp hk
          exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl, hrk.trans (Nat.div_le_self N r)⟩
        rw [← sum_subset hksub (fun k _ hnot => by
          have : ¬ (U / d < k ∧ k ≤ N / r) := fun h => hnot (mem_Ioc.mpr h)
          exact ite_eq_right (by tauto))]
        refine sum_congr rfl (fun k hk => ?_)
        obtain ⟨hkl, hkr⟩ := mem_Ioc.mp hk
        unfold divisorPrimeCoeff
        by_cases hc : d ≤ U ∧ V < r / d ∧ (r / d).Prime
        · rw [ite_eq_left hc, ite_eq_left ⟨hd, hc.1, hc.2.1, hc.2.2, hkl, hkr⟩]
        · rw [ite_eq_right hc, zero_mul, ite_eq_right (by tauto)]
      rw [sum_congr rfl hterm]
      simp only [S₂, sum_filter, ← sum_product']
    rw [hR1]
    refine sum_nbij' (fun s => (s.2.1, s.1 / s.2.1, s.2.2))
      (fun t => (t.1 * t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hprod, hdr, hdU, hVp, hpp, hUk, hkN⟩ := mem_filter.mp hs
      obtain ⟨hrI, hdI, hkI⟩ := by
        obtain ⟨h1, h2⟩ := mem_product.mp hprod
        obtain ⟨h21, h22⟩ := mem_product.mp h2
        exact And.intro h1 (And.intro h21 h22)
      have hrpos := (mem_Ioc.mp hrI).1
      have hrN := (mem_Ioc.mp hrI).2
      have hdpos := (mem_Ioc.mp hdI).1
      have hdv : s.2.1 ∣ s.1 := Nat.dvd_of_mem_divisors hdr
      have hmul : s.2.1 * (s.1 / s.2.1) = s.1 := Nat.mul_div_cancel' hdv
      have hppos : 0 < s.1 / s.2.1 := Nat.div_pos (Nat.divisor_le hdr) hdpos
      have hpN : s.1 / s.2.1 ≤ N := (Nat.div_le_self s.1 s.2.1).trans hrN
      have hUdk : U < s.2.1 * s.2.2 := by
        have := (Nat.div_lt_iff_lt_mul hdpos).mp hUk
        rwa [mul_comm] at this
      have hdpk : s.2.1 * (s.1 / s.2.1) * s.2.2 ≤ N := by
        rw [hmul]
        have := (Nat.le_div_iff_mul_le hrpos).mp hkN
        rwa [mul_comm] at this
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hdI, mem_product.mpr ⟨mem_Ioc.mpr ⟨hppos, hpN⟩, hkI⟩⟩,
        hdU, hVp, hpp, hUdk, hdpk⟩
    · intro t ht
      obtain ⟨hprod, hdU, hVp, hpp, hUdk, hdpk⟩ := mem_filter.mp ht
      obtain ⟨hdI, hpI, hkI⟩ := by
        obtain ⟨h1, h2⟩ := mem_product.mp hprod
        obtain ⟨h21, h22⟩ := mem_product.mp h2
        exact And.intro h1 (And.intro h21 h22)
      have hdpos := (mem_Ioc.mp hdI).1
      have hppos := (mem_Ioc.mp hpI).1
      have hkpos := (mem_Ioc.mp hkI).1
      have hrpos : 0 < t.1 * t.2.1 := Nat.mul_pos hdpos hppos
      have hrN : t.1 * t.2.1 ≤ N :=
        (Nat.le_mul_of_pos_right _ hkpos).trans hdpk
      have hdr : t.1 ∈ (t.1 * t.2.1).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hrpos.ne'⟩
      have hdiv_eq : t.1 * t.2.1 / t.1 = t.2.1 := Nat.mul_div_cancel_left t.2.1 hdpos
      have hUk : U / t.1 < t.2.2 := (Nat.div_lt_iff_lt_mul hdpos).mpr (by rwa [mul_comm])
      have hkN : t.2.2 ≤ N / (t.1 * t.2.1) := (Nat.le_div_iff_mul_le hrpos).mpr (by rwa [mul_comm])
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hrpos, hrN⟩, mem_product.mpr ⟨hdI, hkI⟩⟩,
        hdr, hdU, by rwa [hdiv_eq], by rwa [hdiv_eq], hUk, hkN⟩
    · intro s hs
      obtain ⟨_, hdr, _, _, _, _, _⟩ := mem_filter.mp hs
      ext <;> dsimp
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdr)
    · intro t ht
      obtain ⟨hprod, _, _, _, _, _⟩ := mem_filter.mp ht
      have hdpos := (mem_Ioc.mp (mem_product.mp hprod).1).1
      ext <;> dsimp
      exact Nat.mul_div_cancel_left t.2.1 hdpos
    · intro s hs
      obtain ⟨_, hdr, _, _, _, _, _⟩ := mem_filter.mp hs
      have hmul : s.2.1 * (s.1 / s.2.1) = s.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdr)
      dsimp only [F]
      rw [hmul]
  rw [hLHS, hRHS]

/-- Pointwise bound for `shortDivisorPrimePartUV`, extending `short_divisor_prime_bound`
to arbitrary cutoffs `(U, V)`. -/
theorem short_divisor_prime_bound_uv
    (α : ℝ) (a : ℤ) (q U V N A : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (D : ℝ) (hD : 0 ≤ D) (hd : ∀ r ≤ N, (r.divisors.card : ℝ) ≤ D) :
    ‖shortDivisorPrimePartUV U V N A α‖ ≤
      2 * Real.log N * D * OAI.Problem337.RealTypeI.hyperbolicCost (N : ℝ) (min A N) q := by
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
        rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
        omega
      have hsub : Ioc 0 l ⊆ Ioc 0 (N / r) := fun _ hk => mem_Ioc.mpr
        ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hl⟩
      rw [hs, eq_sub_of_add_eq (sum_sdiff hsub :
        (∑ k ∈ Ioc 0 (N / r) \ Ioc 0 l, f r k) + (∑ k ∈ Ioc 0 l, f r k) =
          ∑ k ∈ Ioc 0 (N / r), f r k)]
      exact (norm_sub_le _ _).trans (by
        rw [two_mul]
        exact add_le_add
          (OAI.Problem337.VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N r _ le_rfl)
          (OAI.Problem337.VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N r _ hl))
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hl), sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (hB r)
  have hcoeff (r : ℕ) (hr : r ≤ N) (d : ℕ) : ‖divisorPrimeCoeff U V r d‖ ≤ Real.log N := by
    unfold divisorPrimeCoeff
    split_ifs with h
    · simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.log_natCast_nonneg (r / d))]
      have hl : Real.log (r / d : ℕ) ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast h.2.2.pos)
          (by exact_mod_cast (Nat.div_le_self r d).trans hr)
      exact (mul_le_mul (abs_real_moebius_le_one d) hl (Real.log_natCast_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · simpa using Real.log_natCast_nonneg N
  have hfiber (r : ℕ) (hr : r ≤ N) :
      ‖∑ d ∈ r.divisors, divisorPrimeCoeff U V r d * ∑ k ∈ Ioc (U / d) (N / r), f r k‖ ≤
        (2 * Real.log N * D) * B r := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ r.divisors, Real.log N * (2 * B r) := by
        apply sum_le_sum
        intro d _
        rw [norm_mul]
        exact mul_le_mul (hcoeff r hr d) (hinterval r (U / d)) (norm_nonneg _)
          (Real.log_natCast_nonneg N)
      _ = (r.divisors.card : ℝ) * (Real.log N * (2 * B r)) := by simp
      _ ≤ D * (Real.log N * (2 * B r)) :=
        mul_le_mul_of_nonneg_right (hd r hr)
          (mul_nonneg (Real.log_natCast_nonneg N) (mul_nonneg (by norm_num) (hB r)))
      _ = (2 * Real.log N * D) * B r := by ring
  unfold shortDivisorPrimePartUV
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Ioc 0 (min A N), (2 * Real.log N * D) * B r :=
      sum_le_sum (fun r hr => hfiber r ((mem_Ioc.mp hr).2.trans (min_le_right _ _)))
    _ = (2 * Real.log N * D) * ∑ r ∈ Ioc 0 (min A N), B r := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (OAI.Problem337.VaughanHyperbolic.sum_variable_reciprocal_Ioc_le
        α a q hq hcop happrox N (min A N)) (by positivity)

/-- Complete formalization of the `r ≤ A = ⌊N ^ (17 / 24)⌋₊` quadratic-mean bound
`O_δ(N ^ (23 / 12 + δ))` over `band N`, uniform in `(U, V)` and the reduced choice `a`. -/
theorem short_divisor_prime_energy_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ U V : ℕ, ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N, ‖shortDivisorPrimePartUV U V N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_of_le (show (0 : ℝ) < δ / 4 by positivity)
  have hlog := eventually_const_log_pow_le_rpow ((64 * C) ^ 2) 4
    (show (0 : ℝ) < δ / 2 by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlog
  refine ⟨K, ?_⟩
  intro N hNK hN2 U V a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hA : (cut17_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Nat.floor_le (by positivity)
  have hroot : Real.sqrt N ≤ (N : ℝ) ^ (17 / 24 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpt (q : ℕ) (hq : q ∈ band N) :
      ‖shortDivisorPrimePartUV U V N (cut17_24 N) ((a q : ℝ) / q)‖ ≤
        64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ) := by
    obtain ⟨hprime, hqN, hqle, hqdiv⟩ := band_mem_bounds hN2 hq
    obtain ⟨_, hcop⟩ := ha q hprime
    have happrox : |((a q : ℝ) / q) - ((a q : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simp
    have h1 := short_divisor_prime_bound_uv ((a q : ℝ) / q) (a q : ℤ) q U V N (cut17_24 N)
      hprime.pos hcop.isCoprime happrox (C * (N : ℝ) ^ (δ / 4)) (by positivity) (hdiv N)
    have hhyp := OAI.Problem337.VaughanHyperbolic.hyperbolicCost_min_le N (cut17_24 N) q
      (by omega) hprime.pos hqN
    have henv : (N : ℝ) / q + (cut17_24 N : ℝ) + q ≤ 4 * (N : ℝ) ^ (17 / 24 : ℝ) := by linarith
    have hlogN : Real.log (N : ℝ) ≤ typeIILogScale N := log_nat_le_typeIILogScale N N le_rfl
    have hscale : (1 + Real.log (2 * (N : ℝ))) = typeIILogScale N := rfl
    have hL0 : 0 ≤ typeIILogScale N := by linarith [one_le_typeIILogScale N]
    calc
      ‖shortDivisorPrimePartUV U V N (cut17_24 N) ((a q : ℝ) / q)‖
          ≤ 2 * Real.log N * (C * (N : ℝ) ^ (δ / 4)) *
              (8 * ((N : ℝ) / q + (cut17_24 N : ℝ) + q) * typeIILogScale N) :=
            h1.trans (mul_le_mul_of_nonneg_left (hhyp.trans_eq (by rw [hscale])) (by positivity))
      _ ≤ 2 * typeIILogScale N * (C * (N : ℝ) ^ (δ / 4)) *
            (8 * (4 * (N : ℝ) ^ (17 / 24 : ℝ)) * typeIILogScale N) := by
            gcongr
      _ = 64 * C * (typeIILogScale N) ^ 2 * ((N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (δ / 4 : ℝ)) := by
            ring
      _ = 64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ) := by
            rw [← Real.rpow_add hNpos]
  have hsum :
      (∑ q ∈ band N, ‖shortDivisorPrimePartUV U V N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        Real.sqrt N * (64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ _q ∈ band N,
            (64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 :=
            sum_le_sum (fun q hq => pow_le_pow_left₀ (norm_nonneg _) (hpt q hq) 2)
      _ = ((band N).card : ℝ) *
            (64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (sq_nonneg _)
  have hexp :
      Real.sqrt N * ((N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (δ / 2 : ℝ) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  calc
    _ ≤ Real.sqrt N * (64 * C * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 := hsum
    _ = ((64 * C) ^ 2 * (typeIILogScale N) ^ 4) *
          (Real.sqrt N * ((N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2) := by ring
    _ ≤ (N : ℝ) ^ (δ / 2 : ℝ) * (Real.sqrt N * ((N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hK N hNK) (by positivity)
    _ = Real.sqrt N * ((N : ℝ) ^ (17 / 24 + δ / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (δ / 2 : ℝ) := by ring
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp

/-- Support characterization of the remaining cube-root Vaughan triples `(d, p, k)`:
every active term has `d ≤ ⌊N ^ (1 / 3)⌋₊`, `p` prime with `N ^ (3 / 8) < p`,
`2 ≤ k`, `k < N ^ (7 / 24)`, and `d * p * k ≤ N`. -/
theorem longDivisorPrimePart_cube_support {N r d k : ℕ} (hN : 1 ≤ N)
    (hr : r ∈ Ioc (min (cut17_24 N) N) N)
    (hd : d ∈ r.divisors)
    (hcoeff : d ≤ cubeRootCut N ∧ cubeRootCut N < r / d ∧ (r / d).Prime)
    (hk : k ∈ Ioc (cubeRootCut N / d) (N / r)) :
    let p := r / d
    d ≤ cubeRootCut N ∧ p.Prime ∧ (N : ℝ) ^ (3 / 8 : ℝ) < (p : ℝ) ∧
      2 ≤ k ∧ (k : ℝ) < (N : ℝ) ^ (7 / 24 : ℝ) ∧ d * p * k ≤ N := by
  intro p
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA_le_N : cut17_24 N ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (17 / 24 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hrA : cut17_24 N < r := by
    have h1 := (mem_Ioc.mp hr).1
    rwa [min_eq_left hA_le_N] at h1
  have hr_gt : (N : ℝ) ^ (17 / 24 : ℝ) < (r : ℝ) :=
    (Nat.lt_floor_add_one ((N : ℝ) ^ (17 / 24 : ℝ))).trans_le (by exact_mod_cast hrA)
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdRpos : (0 : ℝ) < d := Nat.cast_pos.2 hdpos
  have hdle : (d : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    (show (d : ℝ) ≤ (cubeRootCut N : ℝ) by exact_mod_cast hcoeff.1).trans
      (Nat.floor_le (by positivity))
  have hdp : d * p = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hp_gt : (N : ℝ) ^ (3 / 8 : ℝ) < (p : ℝ) := by
    have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) = (N : ℝ) ^ (17 / 24 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlt : (d : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) < (d : ℝ) * (p : ℝ) := by
      calc (d : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)
          ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hdle (by positivity)
        _ = (N : ℝ) ^ (17 / 24 : ℝ) := hprod
        _ < (r : ℝ) := hr_gt
        _ = (d : ℝ) * (p : ℝ) := by exact_mod_cast hdp.symm
    exact lt_of_mul_lt_mul_left hlt hdRpos.le
  have hk2 : 2 ≤ k := by
    have h1 : 1 ≤ cubeRootCut N / d := Nat.div_pos hcoeff.1 hdpos
    have h2 := (mem_Ioc.mp hk).1
    omega
  have hrpos : 0 < r := by omega
  have hrk : r * k ≤ N := by
    have := (Nat.le_div_iff_mul_le hrpos).mp (mem_Ioc.mp hk).2
    rwa [mul_comm] at this
  have hk_lt : (k : ℝ) < (N : ℝ) ^ (7 / 24 : ℝ) := by
    have hprod : (N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (7 / 24 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlt : (N : ℝ) ^ (17 / 24 : ℝ) * (k : ℝ) < (N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (7 / 24 : ℝ) := by
      calc (N : ℝ) ^ (17 / 24 : ℝ) * (k : ℝ)
          < (r : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hr_gt hkpos
        _ ≤ (N : ℝ) := by exact_mod_cast hrk
        _ = (N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (7 / 24 : ℝ) := hprod.symm
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  refine ⟨hcoeff.1, hcoeff.2.2, hp_gt, hk2, hk_lt, ?_⟩
  rwa [hdp]

/-! ## Section 4: Wiring `Task62d5ff312e34770dc228a989` and Exact Vaughan Reductions -/

private lemma band_split_hi_low (N : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ band N, f q) = (∑ q ∈ hiBand N, f q) + (∑ q ∈ lowBand N, f q) := by
  have hcompl : lowBand N = (band N).filter (fun q => ¬ ((N : ℝ) ^ (11 / 60 : ℝ) ≤ largeNumCount N q)) := by
    ext q
    simp only [lowBand, mem_filter, not_le]
  rw [hiBand, hcompl, sum_filter_add_sum_filter_not]

private lemma norm_sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sq_sub_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Exact squared `L^2` bound for the difference between `mangoldtSum N` and
`longDivisorPrimePartUV (U N) (V N) N (cut17_24 N)` over `band N`, for any admissible
Vaughan cutoff schedule `U, V`. -/
theorem general_vaughan_error_energy (U V : ℕ → ℕ)
    (hUpos : ∀ᶠ N : ℕ in atTop, 1 ≤ U N)
    (hUle : ∀ᶠ N : ℕ in atTop, (U N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hVle : ∀ᶠ N : ℕ in atTop, (V N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hUVle : ∀ᶠ N : ℕ in atTop, (U N : ℝ) * (V N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hVlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 : ℝ) ≤ (V N : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N,
        ‖mangoldtSum N ((a q : ℝ) / q) -
          longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨K₁, hK₁⟩ := general_typeII_power_energy_eventually U V hVlow (δ / 2) hδ2
  obtain ⟨K₂, hK₂⟩ := short_divisor_prime_energy_eventually (δ / 2) hδ2
  have hlog := eventually_const_log_pow_le_rpow (98 ^ 2 : ℝ) 4 hδ2
  have hrpow := ((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (9 : ℝ))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
    ((((((hUpos.and hUle).and hVle).and hUVle).and hlog).and hrpow))
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro N hN hN2 a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNK₁ : K₁ ≤ N := (le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN
  have hNK₂ : K₂ ≤ N := (le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN
  have hNK₃ : K₃ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨⟨⟨⟨⟨hUp, hUl⟩, hVl⟩, hUVl⟩, hlogN⟩, h9⟩ := hK₃ N hNK₃
  have htypeI_energy :
      (∑ q ∈ band N,
        ‖mangoldtSum N ((a q : ℝ) / q) -
          weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N))‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by
    have hpt (q : ℕ) (hq : q ∈ band N) :
        ‖mangoldtSum N ((a q : ℝ) / q) -
          weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N))‖ ≤
          98 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) :=
      mangoldtSum_sub_typeII_bound N (U N) (V N) q (a q) hN2 hq
        (ha q (mem_filter.mp hq).2.1).2 hUl hVl hUVl
    have hexp : Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ (δ / 2) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le,
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    calc
      _ ≤ ∑ _q ∈ band N, (98 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
            sum_le_sum (fun q hq => pow_le_pow_left₀ (norm_nonneg _) (hpt q hq) 2)
      _ = ((band N).card : ℝ) * (98 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by simp
      _ ≤ Real.sqrt N * (98 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (sq_nonneg _)
      _ = (98 ^ 2 * (typeIILogScale N) ^ 4) * (Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (δ / 2) * (Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hlogN (by positivity)
      _ = Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ (δ / 2) := by ring
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := hexp
  have hpp_energy := hK₁ N hNK₁ hN2 a ha
  have hshort_energy := hK₂ N hNK₂ hN2 (U N) (V N) a ha
  have hdecomp (q : ℕ) :
      mangoldtSum N ((a q : ℝ) / q) -
        longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q) =
      (mangoldtSum N ((a q : ℝ) / q) -
        weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N))) +
      weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower (U N) (V N)) +
      shortDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q) := by
    have h1 : weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N)) =
        weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPrime (U N) (V N)) +
        weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower (U N) (V N)) := by
      rw [vaughanTypeIIWeight_eq_prime_add_power, weightedSum_add]
    rw [h1, vaughan_prime_typeII_split (U N) (V N) N (cut17_24 N) hUp]
    ring
  have hsq3 (z₁ z₂ z₃ : ℂ) : ‖z₁ + z₂ + z₃‖ ^ 2 ≤ 3 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
    have htri : ‖z₁ + z₂ + z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
      linarith [norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
    have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₃‖)]
  calc
    (∑ q ∈ band N,
      ‖mangoldtSum N ((a q : ℝ) / q) -
        longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2)
        ≤ ∑ q ∈ band N, 3 * (
            ‖mangoldtSum N ((a q : ℝ) / q) -
              weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N))‖ ^ 2 +
            ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower (U N) (V N))‖ ^ 2 +
            ‖shortDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) := by
          apply sum_le_sum
          intro q _
          rw [hdecomp q]
          exact hsq3 _ _ _
    _ = 3 * ((∑ q ∈ band N,
            ‖mangoldtSum N ((a q : ℝ) / q) -
              weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIWeight (U N) (V N))‖ ^ 2) +
          (∑ q ∈ band N,
            ‖weightedSum (Ioc 0 N) (phaseAt ((a q : ℝ) / q)) (vaughanTypeIIPower (U N) (V N))‖ ^ 2) +
          (∑ q ∈ band N,
            ‖shortDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2)) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ 9 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
          rw [← Real.rpow_add hNpos]
          congr 1; ring

/-- Helper: combine a `lowBand` bound on `mangoldtSum` with `Task62d5ff312e34770dc228a989`
to obtain the exact frozen `L-goldbach-worst-numerator-quadratic-mean` conclusion. -/
theorem lowBand_suffices_for_target
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ lowBand N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  dsimp only
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨K₁, hK₁⟩ := Conjectures.Cuts.Task62d5ff312e34770dc228a989 η hη
  obtain ⟨K₂, hK₂⟩ := hlow (η / 2) hη2
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη2).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro N hN hN2 a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhi : (∑ q ∈ hiBand N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
      (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 :=
    hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
  have hlo : (∑ q ∈ lowBand N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
      (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 := by
    have h1 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (η / 2) := hK₃ N ((le_max_right _ _).trans hN)
    have h3 : (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * 2 ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * (N : ℝ) ^ (η / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [← Real.rpow_add hNpos, show (23 : ℝ) / 12 + η / 2 + η / 2 = (23 : ℝ) / 12 + η by ring] at h3
    linarith
  change (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)
  rw [band_split_hi_low]
  linarith

/-- Unified lossless reduction for any admissible Vaughan cutoff schedule `U, V`:
the exact frozen target `L-goldbach-worst-numerator-quadratic-mean` holds if and only if
the remaining `r = d * p > ⌊N ^ (17 / 24)⌋₊` prime Type II sum satisfies the `N ^ (23 / 12 + δ)`
bound over `lowBand N`. -/
theorem general_vaughan_band_reduction_iff (U V : ℕ → ℕ)
    (hUpos : ∀ᶠ N : ℕ in atTop, 1 ≤ U N)
    (hUle : ∀ᶠ N : ℕ in atTop, (U N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hVle : ∀ᶠ N : ℕ in atTop, (V N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hUVle : ∀ᶠ N : ℕ in atTop, (U N : ℝ) * (V N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hVlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 : ℝ) ≤ (V N : ℝ)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N,
        ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  dsimp only
  constructor
  · intro htarget δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := htarget (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := general_vaughan_error_energy U V hUpos hUle hVle hUVle hVlow (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) K₃, ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₃ N ((le_max_right _ _).trans hN)
    have hsub :
        (∑ q ∈ lowBand N,
          ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        ∑ q ∈ band N,
          ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have htri (q : ℕ) :
        ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 ≤
          2 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖mangoldtSum N ((a q : ℝ) / q) -
            longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 := by
      have heq : longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q) =
          mangoldtSum N ((a q : ℝ) / q) -
            (mangoldtSum N ((a q : ℝ) / q) -
              longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)) := by ring
      conv_lhs => rw [heq]
      exact norm_sq_sub_le _ _
    calc
      _ ≤ ∑ q ∈ band N,
            (2 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖mangoldtSum N ((a q : ℝ) / q) -
                longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) :=
            hsub.trans (sum_le_sum (fun q _ => htri q))
      _ = 2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q) -
                longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
  · intro hlong
    apply lowBand_suffices_for_target
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := hlong (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := general_vaughan_error_energy U V hUpos hUle hVle hUVle hVlow (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) K₃, ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N,
        ‖mangoldtSum N ((a q : ℝ) / q) -
          longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₃ N ((le_max_right _ _).trans hN)
    have htri (q : ℕ) :
        ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤
          2 * ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖mangoldtSum N ((a q : ℝ) / q) -
            longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 := by
      have heq : mangoldtSum N ((a q : ℝ) / q) =
          longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q) +
            (mangoldtSum N ((a q : ℝ) / q) -
              longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)) := by ring
      conv_lhs => rw [heq]
      exact norm_sq_add_le _ _
    calc
      _ ≤ ∑ q ∈ lowBand N,
            (2 * ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 +
              2 * ‖mangoldtSum N ((a q : ℝ) / q) -
                longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) :=
            sum_le_sum (fun q _ => htri q)
      _ = 2 * (∑ q ∈ lowBand N,
            ‖longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ lowBand N, ‖mangoldtSum N ((a q : ℝ) / q) -
            longDivisorPrimePartUV (U N) (V N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring

/-- Complete cube-root Vaughan reduction closing the prose reduction of `README.md`:
the frozen target `L-goldbach-worst-numerator-quadratic-mean` is equivalent to the
`N ^ (23 / 12 + δ)` quadratic-mean bound on `longDivisorPrimePartUV` at cube-root
cutoffs (`d ≤ ⌊N^(1/3)⌋₊`, `p > N^(3/8)`, `2 ≤ k < N^(7/24)`), restricted to `lowBand N`. -/
theorem cube_vaughan_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N,
        ‖longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  apply general_vaughan_band_reduction_iff cubeRootCut cubeRootCut
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h1 : (cubeRootCut N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc (cubeRootCut N : ℝ) * (cubeRootCut N : ℝ)
        ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · filter_upwards [eventually_ge_atTop (4096 : ℕ)] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    have hN4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN
    have hgap : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ = (4096 : ℝ) ^ (1 / 12 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hN4096 (by norm_num)
    have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hsplit : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))]
    dsimp only [cubeRootCut]
    linarith

/-! ## Section 5: Sharper `U = 1, V = ⌊N^(17/24)⌋₊` Pure-Prime Double-Sum Reduction -/

/-- The pure-prime double tail sum with `2 ≤ k ≤ ⌊N^(7/24)⌋₊` and primes `p > ⌊N^(17/24)⌋₊`
satisfying `k * p ≤ N`. Notice there is no divisor variable `d` and no Moebius weight. -/
noncomputable def doublePrimeTail (N : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Ioc 1 (cut7_24 N),
    ∑ p ∈ (Ioc (cut17_24 N) (N / k)).filter Nat.Prime,
      (Real.log (p : ℕ) : ℂ) * OAI.Problem337.RealPhase.phase (α * (k * p : ℕ))

private lemma sum_inv_sqrt_Ioc_le (K : ℕ) :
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
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        nlinarith
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

/-- At `U = 1`, `typeIICoefficient 1 m = -1` for every `m ≥ 2`. -/
lemma typeIICoefficient_one_eq_neg_one {m : ℕ} (hm : 2 ≤ m) :
    typeIICoefficient 1 m = -1 := by
  rw [typeII_eq_neg_short_moebius_sum 1 m (by omega)]
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [sum_eq_single 1]
  · simp [shortPart]
  · intro d hd hd1
    have hgt : ¬ d ≤ 1 := by
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      omega
    simp [shortPart, hgt]
  · intro hnot; exact absurd h1 hnot

/-- Exact algebraic identity: at `U = 1, V = ⌊N^(17/24)⌋₊`, the prime Type II sum
equals `-doublePrimeTail N α`. -/
theorem unit_typeII_prime_eq_neg_doublePrimeTail (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    weightedSum (Ioc 0 N) (phaseAt α) (vaughanTypeIIPrime 1 (cut17_24 N)) =
      -doublePrimeTail N α := by
  unfold vaughanTypeIIPrime doublePrimeTail
  rw [weightedSum_mul, ← sum_neg_distrib]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hK_le_N : cut7_24 N ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (7 / 24 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hsub : Ioc 1 (cut7_24 N) ⊆ Ioc 0 N := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
    exact mem_Ioc.mpr ⟨by omega, h2.trans hK_le_N⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl (fun k hk => ?_)
    have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [typeIICoefficient_one_eq_neg_one hk2, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    apply congrArg Neg.neg
    have hpsub : (Ioc (cut17_24 N) (N / k)).filter Nat.Prime ⊆ Ioc 0 (N / k) := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Ioc.mpr ⟨by omega, h2⟩
    rw [← sum_subset hpsub]
    · refine sum_congr rfl (fun p hp => ?_)
      obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
      have hpV : cut17_24 N < p := (mem_Ioc.mp hpI).1
      simp only [longPart, primeLambda, ArithmeticFunction.coe_mk, hpV, hpp, ite_true,
        ArithmeticFunction.vonMangoldt_apply_prime hpp, phaseAt, Nat.cast_mul]
    · intro p hp hnot
      by_cases hcond : cut17_24 N < p ∧ p.Prime
      · exfalso
        exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcond.1, (mem_Ioc.mp hp).2⟩, hcond.2⟩)
      · unfold longPart primeLambda
        simp only [ArithmeticFunction.coe_mk]
        by_cases hv : cut17_24 N < p
        · have hnp : ¬ p.Prime := fun h => hcond ⟨hv, h⟩
          simp [hv, hnp]
        · simp [hv]
  · intro k hk hnot
    by_cases hk1 : k ≤ 1
    · rw [typeIICoefficient_eq_zero 1 k hk1, Complex.ofReal_zero, zero_mul]
    · have hkgt : cut7_24 N < k := by
        have h1 := (mem_Ioc.mp hk).1
        by_contra! hle
        exact hnot (mem_Ioc.mpr ⟨by omega, hle⟩)
      have hkr : (N : ℝ) ^ (7 / 24 : ℝ) < (k : ℝ) :=
        (Nat.lt_floor_add_one ((N : ℝ) ^ (7 / 24 : ℝ))).trans_le (by exact_mod_cast hkgt)
      have hVr : (N : ℝ) ^ (17 / 24 : ℝ) < ((cut17_24 N + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have hprod : (N : ℝ) < (k : ℝ) * ((cut17_24 N + 1 : ℕ) : ℝ) := by
        calc (N : ℝ) = (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
          _ < (k : ℝ) * ((cut17_24 N + 1 : ℕ) : ℝ) :=
              mul_lt_mul'' hkr hVr (by positivity) (by positivity)
      have hprodN : N < k * (cut17_24 N + 1) := by exact_mod_cast hprod
      have hdivle : N / k ≤ cut17_24 N := by
        have hkpos : 0 < k := by omega
        have hlt : N / k < cut17_24 N + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rwa [mul_comm])
        omega
      have hzero : (∑ p ∈ Ioc 0 (N / k), (longPart (cut17_24 N) primeLambda p : ℂ) *
          phaseAt α (k * p)) = 0 := by
        apply sum_eq_zero
        intro p hp
        have hple : p ≤ cut17_24 N := (mem_Ioc.mp hp).2.trans hdivle
        simp [longPart, not_lt.mpr hple]
      rw [hzero, mul_zero]

/-- Pointwise bound for the higher prime powers in the `U = 1, V = ⌊N^(17/24)⌋₊`
hyperbola splitting: unconditionally `≤ 4 * N ^ (31 / 48) * Real.log N`, without
needing any large sieve or divisor bound. -/
theorem unit_typeII_power_pointwise_bound (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    ‖weightedSum (Ioc 0 N) (phaseAt α) (vaughanTypeIIPower 1 (cut17_24 N))‖ ≤
      4 * (N : ℝ) ^ (31 / 48 : ℝ) * Real.log N := by
  unfold vaughanTypeIIPower
  rw [weightedSum_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hK_le_N : cut7_24 N ≤ N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (7 / 24 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hsub : Ioc 1 (cut7_24 N) ⊆ Ioc 0 N := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hk
    exact mem_Ioc.mpr ⟨by omega, h2.trans hK_le_N⟩
  have htrunc :
      (∑ k ∈ Ioc 0 N, (typeIICoefficient 1 k : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), (longPart (cut17_24 N) powerLambda m : ℂ) * phaseAt α (k * m)) =
      ∑ k ∈ Ioc 1 (cut7_24 N), (typeIICoefficient 1 k : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), (longPart (cut17_24 N) powerLambda m : ℂ) * phaseAt α (k * m) := by
    symm
    apply sum_subset hsub
    intro k hk hnot
    by_cases hk1 : k ≤ 1
    · rw [typeIICoefficient_eq_zero 1 k hk1, Complex.ofReal_zero, zero_mul]
    · have hkgt : cut7_24 N < k := by
        by_contra! hle
        exact hnot (mem_Ioc.mpr ⟨by omega, hle⟩)
      have hkr : (N : ℝ) ^ (7 / 24 : ℝ) < (k : ℝ) :=
        (Nat.lt_floor_add_one ((N : ℝ) ^ (7 / 24 : ℝ))).trans_le (by exact_mod_cast hkgt)
      have hVr : (N : ℝ) ^ (17 / 24 : ℝ) < ((cut17_24 N + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hprod : (N : ℝ) < (k : ℝ) * ((cut17_24 N + 1 : ℕ) : ℝ) := by
        calc (N : ℝ) = (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
          _ < (k : ℝ) * ((cut17_24 N + 1 : ℕ) : ℝ) :=
              mul_lt_mul'' hkr hVr (by positivity) (by positivity)
      have hprodN : N < k * (cut17_24 N + 1) := by exact_mod_cast hprod
      have hdivle : N / k ≤ cut17_24 N := by
        have hkpos : 0 < k := by omega
        have hlt : N / k < cut17_24 N + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rwa [mul_comm])
        omega
      have hzero : (∑ m ∈ Ioc 0 (N / k), (longPart (cut17_24 N) powerLambda m : ℂ) *
          phaseAt α (k * m)) = 0 :=
        sum_eq_zero (fun m hm => by simp [longPart, not_lt.mpr ((mem_Ioc.mp hm).2.trans hdivle)])
      rw [hzero, mul_zero]
  rw [htrunc]
  have hinner (k : ℕ) (hk : k ∈ Ioc 1 (cut7_24 N)) :
      ‖(typeIICoefficient 1 k : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), (longPart (cut17_24 N) powerLambda m : ℂ) * phaseAt α (k * m)‖ ≤
      2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
    have hk2 : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [typeIICoefficient_one_eq_neg_one hk2, norm_mul]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, norm_neg, norm_one, one_mul]
    rcases eq_or_ne (N / k) 0 with h0 | hnkpos
    · rw [h0]; simp; positivity
    have hnk1 : 1 ≤ N / k := Nat.pos_of_ne_zero hnkpos
    have hsum_pp :
        (∑ m ∈ Ioc 0 (N / k), ‖(longPart (cut17_24 N) powerLambda m : ℂ) * phaseAt α (k * m)‖) ≤
          2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ m ∈ Ioc 0 (N / k), if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
          apply sum_le_sum
          intro m _
          rw [norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs]
          apply (abs_longPart_le (cut17_24 N) powerLambda m).trans
          change |if m.Prime then 0 else ArithmeticFunction.vonMangoldt m| ≤ _
          split_ifs
          · simp
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ = Chebyshev.psi ((N / k : ℕ) : ℝ) - Chebyshev.theta ((N / k : ℕ) : ℝ) := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
          refine sum_congr rfl (fun m _ => by by_cases hp : m.Prime <;> simp [hp])
        _ ≤ 2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) :=
          Chebyshev.psi_sub_theta_le (by exact_mod_cast hnk1)
    have hsqrt_div : Real.sqrt ((N / k : ℕ) : ℝ) ≤ Real.sqrt N / Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_div hNpos.le]
      exact Real.sqrt_le_sqrt Nat.cast_div_le
    have hlog_div : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hnk1) (by exact_mod_cast Nat.div_le_self N k)
    calc
      _ ≤ ∑ m ∈ Ioc 0 (N / k), ‖(longPart (cut17_24 N) powerLambda m : ℂ) * phaseAt α (k * m)‖ :=
        norm_sum_le _ _
      _ ≤ 2 * Real.sqrt ((N / k : ℕ) : ℝ) * Real.log ((N / k : ℕ) : ℝ) := hsum_pp
      _ ≤ 2 * (Real.sqrt N / Real.sqrt (k : ℝ)) * Real.log N := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_div (by norm_num)) hlog_div
          (Real.log_nonneg (by exact_mod_cast hnk1)) (by positivity)
      _ = 2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by ring
  have hKsqrt : Real.sqrt (cut7_24 N : ℝ) ≤ (N : ℝ) ^ (7 / 48 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((cut7_24 N : ℝ)) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (7 / 24 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by norm_num)
      _ = (N : ℝ) ^ (7 / 48 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
  have hprod_exp : Real.sqrt N * (N : ℝ) ^ (7 / 48 : ℝ) = (N : ℝ) ^ (31 / 48 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
  calc
    _ ≤ ∑ k ∈ Ioc 1 (cut7_24 N),
          2 * Real.sqrt N * Real.log N * ((1 : ℝ) / Real.sqrt (k : ℝ)) :=
        (norm_sum_le _ _).trans (sum_le_sum hinner)
    _ = (2 * Real.sqrt N * Real.log N) * ∑ k ∈ Ioc 1 (cut7_24 N), (1 : ℝ) / Real.sqrt (k : ℝ) := by
        rw [← mul_sum]
    _ ≤ (2 * Real.sqrt N * Real.log N) * ∑ k ∈ Ioc 0 (cut7_24 N), (1 : ℝ) / Real.sqrt (k : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2⟩)
          (fun _ _ _ => by positivity)
    _ ≤ (2 * Real.sqrt N * Real.log N) * (2 * Real.sqrt (cut7_24 N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_Ioc_le _) (by positivity)
    _ ≤ (2 * Real.sqrt N * Real.log N) * (2 * (N : ℝ) ^ (7 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKsqrt (by norm_num)) (by positivity)
    _ = 4 * (Real.sqrt N * (N : ℝ) ^ (7 / 48 : ℝ)) * Real.log N := by ring
    _ = 4 * (N : ℝ) ^ (31 / 48 : ℝ) * Real.log N := by rw [hprod_exp]

/-- Pointwise bound for the `U = 1, V = ⌊N^(17/24)⌋₊` reduction:
at every reduced fraction `b / q` with `q ∈ band N`,
`‖S(N, b / q) + doublePrimeTail N (b / q)‖ ≤ 102 * (typeIILogScale N)^2 * N ^ (17 / 24)`. -/
theorem double_prime_tail_pointwise_bound (N q b : ℕ) (hN : 2 ≤ N) (hq : q ∈ band N)
    (hb : b.Coprime q) :
    ‖mangoldtSum N ((b : ℝ) / q) + doublePrimeTail N ((b : ℝ) / q)‖ ≤
      102 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := by
    push_cast; exact Real.one_le_rpow hN1 (by norm_num)
  have hV : (cut17_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Nat.floor_le (by positivity)
  have hUV : ((1 : ℕ) : ℝ) * (cut17_24 N : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) := by simpa using hV
  have hA := mangoldtSum_sub_typeII_bound N 1 (cut17_24 N) q b hN hq hb hU hV hUV
  have hB := unit_typeII_power_pointwise_bound N hN ((b : ℝ) / q)
  have heq : mangoldtSum N ((b : ℝ) / q) + doublePrimeTail N ((b : ℝ) / q) =
      (mangoldtSum N ((b : ℝ) / q) -
        weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIWeight 1 (cut17_24 N))) +
      weightedSum (Ioc 0 N) (phaseAt ((b : ℝ) / q)) (vaughanTypeIIPower 1 (cut17_24 N)) := by
    rw [vaughanTypeIIWeight_eq_prime_add_power, weightedSum_add,
      unit_typeII_prime_eq_neg_doublePrimeTail N hN]
    ring
  have hL : 1 ≤ typeIILogScale N := one_le_typeIILogScale N
  have hlog : Real.log (N : ℝ) ≤ (typeIILogScale N) ^ 2 := by
    have h1 := log_nat_le_typeIILogScale N N le_rfl
    nlinarith
  have hexp : (N : ℝ) ^ (31 / 48 : ℝ) ≤ (N : ℝ) ^ (17 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hB' : 4 * (N : ℝ) ^ (31 / 48 : ℝ) * Real.log N ≤
      4 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ) := by
    have hmul := mul_le_mul hexp hlog (Real.log_nonneg hN1) (by positivity)
    nlinarith
  rw [heq]
  have := (norm_add_le _ _).trans (add_le_add hA (hB.trans hB'))
  linarith

/-- Quadratic-mean error bound for `mangoldtSum N + doublePrimeTail N` over `band N`,
proved directly without any divisor bound or large sieve. -/
theorem double_prime_tail_error_energy (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  have hlog := eventually_const_log_pow_le_rpow (102 ^ 2 : ℝ) 4 hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlog
  refine ⟨K, ?_⟩
  intro N hNK hN2 a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hexp : Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ δ =
      (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  calc
    _ ≤ ∑ _q ∈ band N, (102 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        sum_le_sum (fun q hq => pow_le_pow_left₀ (norm_nonneg _)
          (double_prime_tail_pointwise_bound N q (a q) hN2 hq (ha q (mem_filter.mp hq).2.1).2) 2)
    _ = ((band N).card : ℝ) * (102 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by simp
    _ ≤ Real.sqrt N * (102 * (typeIILogScale N) ^ 2 * (N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (sq_nonneg _)
    _ = (102 ^ 2 * (typeIILogScale N) ^ 4) * (Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) := by ring
    _ ≤ (N : ℝ) ^ δ * (Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (hK N hNK) (by positivity)
    _ = Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 * (N : ℝ) ^ δ := by ring
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := hexp

/-- Exact lossless equivalence between the frozen target `L-goldbach-worst-numerator-quadratic-mean`
and the pure-prime double tail sum `doublePrimeTail N` over `lowBand N`. -/
theorem double_prime_tail_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  dsimp only
  constructor
  · intro htarget δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := htarget (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := double_prime_tail_error_energy (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) K₃, ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₃ N ((le_max_right _ _).trans hN)
    have hsub : (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤
        ∑ q ∈ band N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have htri (q : ℕ) : ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 ≤
        2 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
        2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 := by
      have heq : doublePrimeTail N ((a q : ℝ) / q) =
          (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)) -
            mangoldtSum N ((a q : ℝ) / q) := by ring
      conv_lhs => rw [heq]
      have h := norm_sq_sub_le (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q))
        (mangoldtSum N ((a q : ℝ) / q))
      linarith
    calc
      _ ≤ ∑ q ∈ band N, (2 * ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 +
            2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) :=
          hsub.trans (sum_le_sum (fun q _ => htri q))
      _ = 2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
  · intro hdouble
    apply lowBand_suffices_for_target
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    obtain ⟨K₁, hK₁⟩ := hdouble (δ / 2) hδ2
    obtain ⟨K₂, hK₂⟩ := double_prime_tail_error_energy (δ / 2) hδ2
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)))
    refine ⟨max (max K₁ K₂) K₃, ?_⟩
    intro N hN hN2 a ha
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
    have h2 : (∑ q ∈ lowBand N,
        ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
        (hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₃ N ((le_max_right _ _).trans hN)
    have htri (q : ℕ) : ‖mangoldtSum N ((a q : ℝ) / q)‖ ^ 2 ≤
        2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
        2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 := by
      have heq : mangoldtSum N ((a q : ℝ) / q) =
          (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)) -
            doublePrimeTail N ((a q : ℝ) / q) := by ring
      conv_lhs => rw [heq]
      have h := norm_sq_sub_le (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q))
        (doublePrimeTail N ((a q : ℝ) / q))
      linarith
    calc
      _ ≤ ∑ q ∈ lowBand N, (2 * ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 +
            2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) :=
          sum_le_sum (fun q _ => htri q)
      _ = 2 * (∑ q ∈ lowBand N, ‖doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) +
          2 * (∑ q ∈ lowBand N, ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring

/-- Unconditional cancellation between the cube-root remaining triple sum (`d ≤ N^(1/3), p > N^(3/8)`)
and `-doublePrimeTail N` (`d = 1, p > N^(17/24)`): their difference has `L^2(band N)` squared norm
at most `N ^ (23 / 12 + δ)`. -/
theorem vaughan_triple_vs_double_tail_energy (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N,
        ‖longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q) +
          doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨K₁, hK₁⟩ := general_vaughan_error_energy cubeRootCut cubeRootCut
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : (cubeRootCut N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      calc (cubeRootCut N : ℝ) * (cubeRootCut N : ℝ)
          ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
        _ ≤ (N : ℝ) ^ (17 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    (by
      filter_upwards [eventually_ge_atTop (4096 : ℕ)] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hNpos : (0 : ℝ) < N := by linarith
      have hN4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN
      have hgap : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = (4096 : ℝ) ^ (1 / 12 : ℝ) := by norm_num
          _ ≤ (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hN4096 (by norm_num)
      have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have hsplit : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
      have h2 : (N : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))]
      dsimp only [cubeRootCut]
      linarith)
    (δ / 2) hδ2
  obtain ⟨K₂, hK₂⟩ := double_prime_tail_error_energy (δ / 2) hδ2
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hδ2).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro N hN hN2 a ha
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 := hK₁ N ((le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
  have h2 := hK₂ N ((le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hN) hN2 a ha
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := hK₃ N ((le_max_right _ _).trans hN)
  have htri (q : ℕ) :
      ‖longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q) +
        doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 ≤
      2 * ‖mangoldtSum N ((a q : ℝ) / q) -
        longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 +
      2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2 := by
    have heq : longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q) +
        doublePrimeTail N ((a q : ℝ) / q) =
        (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)) -
        (mangoldtSum N ((a q : ℝ) / q) -
          longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q)) := by
      ring
    rw [heq]
    have h := norm_sq_sub_le (mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q))
      (mangoldtSum N ((a q : ℝ) / q) -
        longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q))
    linarith
  calc
    _ ≤ ∑ q ∈ band N,
          (2 * ‖mangoldtSum N ((a q : ℝ) / q) -
            longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2 +
          2 * ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) :=
        sum_le_sum (fun q _ => htri q)
    _ = 2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q) -
          longDivisorPrimePartUV (cubeRootCut N) (cubeRootCut N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) +
        2 * (∑ q ∈ band N, ‖mangoldtSum N ((a q : ℝ) / q) + doublePrimeTail N ((a q : ℝ) / q)‖ ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) := by linarith
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring

/-! ## Section 6: Dilated-Numerator Injectivity and Asymmetric Cutoff `(1/4, 11/24)` -/

/-- For `N ≥ 32` and every `q ∈ band N`, the tail multiplier cutoff satisfies `⌊N^(7/24)⌋₊ < q`. -/
theorem cut7_24_lt_band_prime {N q : ℕ} (hN : 32 ≤ N) (hq : q ∈ band N) :
    cut7_24 N < q := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
  have hqmin : Real.sqrt N ≤ 2 * (q : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h2lt : (2 : ℝ) < (N : ℝ) ^ (5 / 24 : ℝ) := by
    have hpow : (2 : ℝ) ^ (24 : ℕ) < (N : ℝ) ^ (5 : ℕ) := by
      calc (2 : ℝ) ^ (24 : ℕ) < (32 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (N : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hN32 5
    have hlt := Real.rpow_lt_rpow (by positivity) hpow (show (0 : ℝ) < 1 / 24 by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) 24, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_mul hNpos.le] at hlt
    norm_num at hlt
    exact hlt
  have hmul : (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (5 / 24 : ℝ) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
  have hKlt : (cut7_24 N : ℝ) < (q : ℝ) := by
    have hfl : (cut7_24 N : ℝ) ≤ (N : ℝ) ^ (7 / 24 : ℝ) := Nat.floor_le (by positivity)
    have hstrict : 2 * (N : ℝ) ^ (7 / 24 : ℝ) < Real.sqrt N := by
      rw [← hmul]
      calc 2 * (N : ℝ) ^ (7 / 24 : ℝ) = (N : ℝ) ^ (7 / 24 : ℝ) * 2 := by ring
        _ < (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (5 / 24 : ℝ) :=
            mul_lt_mul_of_pos_left h2lt (Real.rpow_pos_of_pos hNpos _)
    linarith
  exact_mod_cast hKlt

/-- For `N ≥ 32`, `q ∈ band N`, and reduced `a`, the dilated numerators `k ↦ HMod.hMod (a q * k) q`
for `k ∈ Ioc 1 ⌊N^(7/24)⌋₊` are pairwise distinct reduced numerators modulo `q`. -/
theorem doublePrimeTail_dilated_numerators_inj {N q : ℕ} (hN : 32 ≤ N) (hq : q ∈ band N)
    (a : ℕ → ℕ) (ha : reduced a) :
    (∀ k ∈ Ioc 1 (cut7_24 N),
      HMod.hMod (a q * k) q ∈ (range q).filter (fun r => Nat.Coprime r q)) ∧
    Set.InjOn (fun k => HMod.hMod (a q * k) q) (Ioc 1 (cut7_24 N) : Set ℕ) := by
  have hprime : Nat.Prime q := (mem_filter.mp hq).2.1
  have haq : Nat.Coprime (a q) q := (ha q hprime).2
  have hKlt : cut7_24 N < q := cut7_24_lt_band_prime hN hq
  constructor
  · intro k hk
    obtain ⟨hk1, hkK⟩ := mem_Ioc.mp hk
    have hklt : k < q := lt_of_le_of_lt hkK hKlt
    have hkcop : Nat.Coprime k q :=
      (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hklt)).symm
    have hmulcop : Nat.Coprime (a q * k) q := haq.mul_left hkcop
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hprime.pos), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hmulcop
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨hk₁1, hk₁K⟩ := mem_Ioc.mp hk₁
    obtain ⟨hk₂1, hk₂K⟩ := mem_Ioc.mp hk₂
    have hk₁lt : k₁ < q := lt_of_le_of_lt hk₁K hKlt
    have hk₂lt : k₂ < q := lt_of_le_of_lt hk₂K hKlt
    have hmodeq : a q * k₁ ≡ a q * k₂ [MOD q] := heq
    have hcancel : k₁ ≡ k₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime haq.symm hmodeq
    change HMod.hMod k₁ q = HMod.hMod k₂ q at hcancel
    rwa [Nat.mod_eq_of_lt hk₁lt, Nat.mod_eq_of_lt hk₂lt] at hcancel

noncomputable def quarterCut (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊

noncomputable def cut11_24 (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (11 / 24 : ℝ)⌋₊

/-- Asymmetric Vaughan cutoff specialization `U = ⌊N^(1/4)⌋₊`, `V = ⌊N^(11/24)⌋₊`:
uses the full `U * V ≤ N^(17/24)` Type I budget while keeping genuine bilinear factors
`m > N^(1/4)` and raising the prime factor cutoff from `N^(3/8)` to `N^(11/24)`. -/
theorem asymmetric_vaughan_reduction_iff :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ lowBand N,
        ‖longDivisorPrimePartUV (quarterCut N) (cut11_24 N) N (cut17_24 N) ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) := by
  apply general_vaughan_band_reduction_iff quarterCut cut11_24
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (quarterCut N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (cut11_24 N : ℝ) ≤ (N : ℝ) ^ (11 / 24 : ℝ) := Nat.floor_le (by positivity)
    calc (quarterCut N : ℝ) * (cut11_24 N : ℝ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (11 / 24 : ℝ) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (17 / 24 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  · filter_upwards [eventually_ge_atTop (32 : ℕ)] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
    have hgap : (2 : ℝ) ≤ (N : ℝ) ^ (5 / 24 : ℝ) := by
      have hpow : (2 : ℝ) ^ (24 : ℕ) ≤ (N : ℝ) ^ (5 : ℕ) := by
        calc (2 : ℝ) ^ (24 : ℕ) ≤ (32 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (N : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hN32 5
      have hle := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) < 1 / 24 by norm_num).le
      rw [← Real.rpow_natCast (2 : ℝ) 24, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_mul hNpos.le] at hle
      norm_num at hle
      exact hle
    have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hsplit : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (5 / 24 : ℝ) = (N : ℝ) ^ (11 / 24 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (11 / 24 : ℝ))
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ (N : ℝ) ^ (11 / 24 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))]
    dsimp only [cut11_24]
    linarith

end GoldbachVaughanProgress
