import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b
import Conjectures.Cuts.Task62d5ff312e34770dc228a989
import Conjectures.Cuts.Task17c98b0d6f0fe45a4673b5ae

/-!
Unconditional advances on the dispersion, centered gap-variance, and bad-numerator
routes for the Goldbach worst-numerator quadratic-mean problem:

1. Generalized high-energy and threshold-dependent bad-numerator reductions
   strictly extending Task62d5ff312e34770dc228a989 to every amplitude threshold
   and unifying it with the small-share and N^(17/24) cuts into a hard-core
   spike reduction.
2. Localized spike-dispersion fourth-moment lower bound showing that dispersion
   only needs to be controlled on the spike moduli, with an extra N^(1/12)
   margin above threshold N^(3/4).
3. Complete odd-gap elimination with dispersion O(N^2 log^2 N) and explicit
   middle-window even-gap reduction (H < h <= N - L).
4. Full bridge from prime dispersion to GapResidueKernel signedClassVariance,
   exact identification of intervalModel with the even triangular ramp model,
   uniform O(1) mass-scale bound, normalized zero-total cross reduction, and
   unconditional off-diagonal collision vanishing on short windows.
5. Direct short-divisor reduction via Task17c98b0d6f0fe45a4673b5ae and a formal
   unit-modulus sharpness lower bound demonstrating that L2 bounds alone cannot
   beat N^2.
-/

namespace GoldbachDispersionProgress

open Finset
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open scoped ComplexConjugate

noncomputable local instance (q : ℕ) : Fintype (ZMod q)ˣ := unitFintype q

/-! ### Core definitions -/

def band (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)

noncomputable def expSum (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ range N, c m * Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)

noncomputable def energy (N : ℕ) (a : ℕ → ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ q ∈ band N, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2

def reduced (a : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q

noncomputable def mangoldt (m : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt m : ℝ)

noncomputable def primeWeight (m : ℕ) : ℂ := if m.Prime then mangoldt m else 0

noncomputable def higherPowerWeight (m : ℕ) : ℂ := if m.Prime then 0 else mangoldt m

def numerators (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)

noncomputable def denominatorEnergy (N q : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ b ∈ numerators q, ‖expSum N c ((b : ℝ) / q)‖ ^ 2

noncomputable def badNumerators (N : ℕ) (θ : ℝ) (q : ℕ) : Finset ℕ := by
  classical
  exact (numerators q).filter (fun b => (N : ℝ) ^ θ < ‖expSum N mangoldt ((b : ℝ) / q)‖)

noncomputable def highEnergyBand (N : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q => (N : ℝ) ^ (101 / 60 : ℝ) ≤ denominatorEnergy N q mangoldt)

noncomputable def spikeBand (N : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q =>
    (N : ℝ) ^ (17 / 24 : ℝ) < ‖expSum N mangoldt ((a q : ℝ) / q)‖ ∧
    (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q mangoldt <
      ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ∧
    ((badNumerators N (3 / 4 : ℝ) q).card : ℝ) < (N : ℝ) ^ (11 / 60 : ℝ))

noncomputable def primeSpikeBand (N : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun q =>
    (N : ℝ) ^ (17 / 24 : ℝ) < ‖expSum N primeWeight ((a q : ℝ) / q)‖ ∧
    (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
      ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2)

def primesBelow (N : ℕ) : Finset ℕ := (range N).filter Nat.Prime

noncomputable def primeAtUnit (N q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  expSum N primeWeight ((u.val.val : ℝ) / q)

noncomputable def coefficient (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  unitCharSum (fun u => ((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ)) χ

noncomputable def evenNonprincipal (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact univ.filter (fun χ => χ.Even ∧ χ ≠ 1)

noncomputable def primeDifferences (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N,
    (Real.log r : ℂ) * (Real.log p : ℂ) * χ ((p : ZMod q) - (r : ZMod q))

noncomputable def dispersion (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2

noncomputable def gapWeight (N h : ℕ) : ℝ :=
  ∑ r ∈ (primesBelow N).filter (fun r => r + h ∈ primesBelow N),
    Real.log r * Real.log (r + h : ℕ)

noncomputable def oddGapWeight (N h : ℕ) : ℝ :=
  if Nat.mod h 2 = 1 then gapWeight N h else 0

noncomputable def evenGapWeight (N h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 then gapWeight N h else 0

noncomputable def shortEvenWeight (N H h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ h ≤ H then gapWeight N h else 0

noncomputable def evenMidWeight (N H L h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ H < h ∧ h + L ≤ N then gapWeight N h else 0

noncomputable def terminalEvenWeight (N H L h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ H < h ∧ N < h + L then gapWeight N h else 0

noncomputable def intervalModel (M d q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ range M, ∑ p ∈ range M, χ ((d : ZMod q) * ((p : ZMod q) - (r : ZMod q)))

noncomputable def evenRamp (M h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ h < 2 * M then ((M - h / 2 : ℕ) : ℝ) else 0

/-! ### Centered signed-gap residue variance (matching GapResidueKernel) -/

noncomputable def signedClassMass (N q : ℕ) (w : ℕ → ℝ) (x : ZMod q) : ℝ := by
  classical
  exact ∑ h ∈ Ico 1 (1 + N),
    ((if (h : ZMod q) = x then w h else 0) +
     (if -(h : ZMod q) = x then w h else 0))

noncomputable def signedClassMean (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ u : (ZMod q)ˣ, signedClassMass N q w u) / q.totient

noncomputable def centeredClassMass (N q : ℕ) (w : ℕ → ℝ) (u : (ZMod q)ˣ) : ℝ :=
  signedClassMass N q w u - signedClassMean N q w

noncomputable def signedClassVariance (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ u : (ZMod q)ˣ, (centeredClassMass N q w u) ^ 2

noncomputable def gapMassScale (N : ℕ) (actual model : ℕ → ℝ) : ℝ :=
  (∑ h ∈ Ico 1 (1 + N), actual h) / (∑ h ∈ Ico 1 (1 + N), model h)

noncomputable def normalizedGapResidual (N : ℕ) (actual model : ℕ → ℝ) (h : ℕ) : ℝ :=
  actual h - gapMassScale N actual model * model h

noncomputable def gapCongruenceCross (N q : ℕ) (sign : ZMod q) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ Ico 1 (1 + N), ∑ k ∈ (Ico 1 (1 + N)).erase h,
    if IsUnit (h : ZMod q) ∧ (h : ZMod q) = sign * (k : ZMod q)
      then 2 * w h * w k else 0

noncomputable def gapUnitSquareMass (N q : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ (Ico 1 (1 + N)).filter (fun h : ℕ => IsUnit (h : ZMod q)), (w h) ^ 2

noncomputable def gapNonunitMass (N q : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ (Ico 1 (1 + N)).filter (fun h : ℕ => ¬ IsUnit (h : ZMod q)), w h

/-! ### Basic utilities -/

private theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg (fun x _ => hf x)
  linarith

private theorem nat_mod_two_lt (h : ℕ) : Nat.mod h 2 < 2 :=
  Nat.mod_lt h (by decide)

private theorem nat_mod_two_mul (k : ℕ) : Nat.mod (2 * k) 2 = 0 :=
  Nat.mul_mod_right 2 k

private theorem nat_mod_two_eq_zero_iff (h : ℕ) : Nat.mod h 2 = 0 ↔ 2 * (h / 2) = h := by
  have hdiv : 2 * (h / 2) + Nat.mod h 2 = h := Nat.div_add_mod h 2
  have hlt := nat_mod_two_lt h
  omega

private theorem nat_mod_two_eq_one_iff (h : ℕ) : Nat.mod h 2 = 1 ↔ 2 * (h / 2) + 1 = h := by
  have hdiv : 2 * (h / 2) + Nat.mod h 2 = h := Nat.div_add_mod h 2
  have hlt := nat_mod_two_lt h
  omega

private theorem denominatorEnergy_nonneg (N q : ℕ) (c : ℕ → ℂ) :
    0 ≤ denominatorEnergy N q c :=
  sum_nonneg (fun _ _ => sq_nonneg _)

private theorem band_subset (N : ℕ) : band N ⊆ Icc 1 N.sqrt := by
  intro q hq
  obtain ⟨h2, hQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact mem_Icc.mpr ⟨by omega, hQ⟩

private theorem band_card_le_sqrt (N : ℕ) : ((band N).card : ℝ) ≤ Real.sqrt N := by
  have hn : (band N).card ≤ N.sqrt := by
    have h := card_filter_le (s := Icc 2 N.sqrt) (p := fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
    rw [Nat.card_Icc] at h
    exact h.trans (by omega)
  exact (show ((band N).card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hn).trans
    Real.nat_sqrt_le_real_sqrt

private theorem band_totient {N q : ℕ} (hq : q ∈ band N) :
    Real.sqrt N ≤ 4 * (q.totient : ℝ) := by
  obtain ⟨_, hp, hsize⟩ := mem_filter.mp hq
  have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hn : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hsize
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hsqrt : Real.sqrt N ≤ 2 * (q : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_nonneg (N : ℝ)]
  linarith

private theorem band_two_lt {N q : ℕ} (hN : 17 ≤ N) (hq : q ∈ band N) : 2 < q := by
  have hsize := (mem_filter.mp hq).2.2
  by_contra! hle
  have : 4 * q ^ 2 ≤ 16 := by nlinarith
  omega

private theorem full_large_sieve (N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q c) ≤
      ((Real.pi + 1) * N) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  have hsieve := Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt c
  have hphase (k : ℕ) (x : ℝ) :
      2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * (k : ℝ) * x := by ring
  have hs : (∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q c) ≤
      (Real.pi * N + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    simpa only [denominatorEnergy, numerators, expSum, Nat.zero_add, Nat.Ico_zero_eq_range,
      hphase] using hsieve
  have hsqrt : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  exact hs.trans (mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg (fun m _ => sq_nonneg _)))

private theorem selected_large_sieve (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (c : ℕ → ℂ) :
    energy N a c ≤ ((Real.pi + 1) * N) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  calc
    energy N a c ≤ ∑ q ∈ band N, denominatorEnergy N q c := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hlt, hcop⟩ := ha q (mem_filter.mp hq).2.1
      exact single_le_sum (s := numerators q)
        (f := fun b : ℕ => ‖expSum N c ((b : ℝ) / q)‖ ^ 2)
        (fun b _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr hlt, hcop⟩)
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q c :=
      sum_le_sum_of_subset_of_nonneg (band_subset N) (fun q _ _ => denominatorEnergy_nonneg N q c)
    _ ≤ _ := full_large_sieve N c

private theorem weight_le_log {N m : ℕ} (hm : m ∈ range N) :
    ArithmeticFunction.vonMangoldt m ≤ Real.log N := by
  have hmN : m < N := mem_range.mp hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simpa using Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hmN)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmN.le))

private theorem mangoldt_weights (N : ℕ) (hN : 2 ≤ N) :
    (∑ m ∈ range N, ‖mangoldt m‖ ^ 2) ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ m ∈ range N, ArithmeticFunction.vonMangoldt m * Real.log N := by
      apply sum_le_sum
      intro m hm
      rw [mangoldt, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, sq]
      exact mul_le_mul_of_nonneg_left (weight_le_log hm) ArithmeticFunction.vonMangoldt_nonneg
    _ = (∑ m ∈ range N, ArithmeticFunction.vonMangoldt m) * Real.log N := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.sum_range_vonMangoldt_le N) hlog

private theorem band_total_mangoldt (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, denominatorEnergy N q mangoldt) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N := by
  calc
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q mangoldt :=
      sum_le_sum_of_subset_of_nonneg (band_subset N) (fun q _ _ => denominatorEnergy_nonneg ..)
    _ ≤ _ := full_large_sieve N mangoldt
    _ ≤ ((Real.pi + 1) * N) * ((Real.log 4 + 4) * N * Real.log N) :=
      mul_le_mul_of_nonneg_left (mangoldt_weights N hN) (by positivity)
    _ = _ := by ring

private theorem band_total_prime (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, denominatorEnergy N q primeWeight) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N := by
  have hw : (∑ m ∈ range N, ‖primeWeight m‖ ^ 2) ≤ ∑ m ∈ range N, ‖mangoldt m‖ ^ 2 := by
    apply sum_le_sum
    intro m _
    by_cases h : m.Prime <;> simp [primeWeight, h]
  calc
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q primeWeight :=
      sum_le_sum_of_subset_of_nonneg (band_subset N) (fun q _ _ => denominatorEnergy_nonneg ..)
    _ ≤ _ := full_large_sieve N primeWeight
    _ ≤ ((Real.pi + 1) * N) * ((Real.log 4 + 4) * N * Real.log N) :=
      mul_le_mul_of_nonneg_left (hw.trans (mangoldt_weights N hN)) (by positivity)
    _ = _ := by ring

private theorem small_share_energy_general (N : ℕ) (a : ℕ → ℕ) (c : ℕ → ℂ) (Q : Finset ℕ)
    (hN : 2 ≤ N) (hQ : Q ⊆ band N)
    (hTot : (∑ q ∈ band N, denominatorEnergy N q c) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N)
    (hshare : ∀ q ∈ Q, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2 ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q c) :
    (∑ q ∈ Q, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let s := (N : ℝ) ^ (-(1 / 12 : ℝ))
  have hs : 0 ≤ s := Real.rpow_nonneg hx.le _
  have hscale : s * (N : ℝ) ^ 2 = (N : ℝ) ^ (23 / 12 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hx]
    norm_num
  have hsub : (∑ q ∈ Q, denominatorEnergy N q c) ≤ ∑ q ∈ band N, denominatorEnergy N q c :=
    sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ => denominatorEnergy_nonneg N q c)
  calc
    _ ≤ ∑ q ∈ Q, s * denominatorEnergy N q c := sum_le_sum hshare
    _ = s * ∑ q ∈ Q, denominatorEnergy N q c := (mul_sum ..).symm
    _ ≤ s * ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N) :=
      mul_le_mul_of_nonneg_left (hsub.trans hTot) hs
    _ = (Real.pi + 1) * (Real.log 4 + 4) * (s * (N : ℝ) ^ 2) * Real.log N := by ring
    _ = _ := by rw [hscale]

private theorem higherPower_mass (N : ℕ) (hN : 2 ≤ N) :
    (∑ m ∈ range N, if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) ≤
      2 * Real.sqrt N * Real.log N := by
  calc
    _ ≤ ∑ m ∈ Icc 0 N, if m.Prime then 0 else ArithmeticFunction.vonMangoldt m := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hm).le⟩
      · intro m _ _
        split <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
        ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), sum_filter]
      simp
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ N by omega))

private theorem higherPower_energy (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (hN : 2 ≤ N) :
    energy N a higherPowerWeight ≤
      (2 * (Real.pi + 1)) * N * Real.sqrt N * (Real.log N) ^ 2 := by
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hweights : (∑ m ∈ range N, ‖higherPowerWeight m‖ ^ 2) ≤
      (2 * Real.sqrt N * Real.log N) * Real.log N := by
    calc
      _ ≤ ∑ m ∈ range N, (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
          Real.log N := by
        apply sum_le_sum
        intro m hm
        by_cases hp : m.Prime
        · simp [higherPowerWeight, hp]
        · simp only [higherPowerWeight, hp, ite_false, mangoldt, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, sq]
          exact mul_le_mul_of_nonneg_left (weight_le_log hm) ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ m ∈ range N, if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
          Real.log N := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (higherPower_mass N hN) hlog
  calc
    _ ≤ _ := selected_large_sieve N a ha higherPowerWeight
    _ ≤ ((Real.pi + 1) * N) * ((2 * Real.sqrt N * Real.log N) * Real.log N) :=
      mul_le_mul_of_nonneg_left hweights (by positivity)
    _ = _ := by ring

private theorem energy_le_prime_and_higherPower (N : ℕ) (a : ℕ → ℕ) :
    energy N a mangoldt ≤ 2 * energy N a primeWeight + 2 * energy N a higherPowerWeight := by
  have hsplit (x : ℝ) : expSum N mangoldt x =
      expSum N primeWeight x + expSum N higherPowerWeight x := by
    unfold expSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases hp : m.Prime <;> simp [primeWeight, higherPowerWeight, hp]
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [hsplit]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖expSum N primeWeight ((a q : ℝ) / q)‖ -
      ‖expSum N higherPowerWeight ((a q : ℝ) / q)‖)])

private theorem higherPower_eventually :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      energy N a higherPowerWeight ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
  let C : ℝ := 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ 1 / C * ‖(N : ℝ) ^ (1 / 4 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).bound (by positivity))
  obtain ⟨K, H⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, ?_⟩
  intro N hK hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := H N hK
  rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hl
  have hClog : C * Real.log N ^ 2 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ C * (1 / C * (N : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hl hC.le
      _ = _ := by field_simp
  calc
    _ ≤ C * N * Real.sqrt N * Real.log N ^ 2 := higherPower_energy N a ha hN
    _ = ((N : ℝ) * Real.sqrt N) * (C * Real.log N ^ 2) := by ring
    _ ≤ ((N : ℝ) * Real.sqrt N) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hClog (by positivity)
    _ = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num

/-! ### Pillar 1: High-energy, generalized bad-numerator, and spike-modulus reductions -/

/-- Prime moduli in the band with denominator energy at least N^(101/60) have
cardinality at most O(N^(19/60) log N). -/
theorem high_energy_card_bound (N : ℕ) (hN : 2 ≤ N) :
    ((highEnergyBand N).card : ℝ) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos : 0 < (N : ℝ) ^ (101 / 60 : ℝ) := Real.rpow_pos_of_pos hx _
  have hlower :
      ((highEnergyBand N).card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) ≤
        ∑ q ∈ highEnergyBand N, denominatorEnergy N q mangoldt := by
    calc
      _ = ∑ _q ∈ highEnergyBand N, (N : ℝ) ^ (101 / 60 : ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun q hq => (mem_filter.mp hq).2)
  have hupper :
      (∑ q ∈ highEnergyBand N, denominatorEnergy N q mangoldt) ≤
        (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => denominatorEnergy_nonneg ..)).trans (band_total_mangoldt N hN)
  have hcomb : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hx, show (19 / 60 : ℝ) + 101 / 60 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ hpos
  calc
    ((highEnergyBand N).card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) ≤
        (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N := hlower.trans hupper
    _ = ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log N) *
        (N : ℝ) ^ (101 / 60 : ℝ) := by rw [← hcomb]; ring

/-- High-energy band moduli contribute at most a quarter of the target budget
under any reduced numerator choice. -/
theorem high_energy_band_bound (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ highEnergyBand N, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 4 := by
  let C : ℝ := (Real.pi + 1) * (Real.log 4 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨K₁, hK₁⟩ := Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b (η / 4) (by positivity)
  have habs : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / (4 * C)) * ‖(N : ℝ) ^ (η / 2)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).bound (by positivity))
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp habs
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN₀ hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : C * Real.log N ≤ (N : ℝ) ^ (η / 2) / 4 := by
    have h := hK₂ N (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    calc
      C * Real.log N ≤ C * ((1 / (4 * C)) * (N : ℝ) ^ (η / 2)) :=
        mul_le_mul_of_nonneg_left h hC.le
      _ = _ := by field_simp
  have hpt : ∀ q ∈ highEnergyBand N,
      ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ≤ (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by
    intro q hq
    have hqB : q ∈ band N := (mem_filter.mp hq).1
    obtain ⟨hqI, hqp, hband⟩ := mem_filter.mp hqB
    have hsq : q ^ 2 ≤ N := by
      simpa [pow_two] using Nat.le_sqrt.mp (mem_Icc.mp hqI).2
    obtain ⟨hlt, hcop⟩ := ha q hqp
    have hv := hK₁ N q (a q) (by omega) hN hqp hsq hband hlt hcop ((a q : ℝ) / q) (by
      rw [sub_self, abs_zero]
      positivity)
    have hsqv : ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ≤ ((N : ℝ) ^ (4 / 5 + η / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hpow : ((N : ℝ) ^ (4 / 5 + η / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
      congr 1
      ring
    rwa [hpow] at hsqv
  have hexp1 : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) =
      (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hexp2 : (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * (N : ℝ) ^ (η / 2) =
      (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    (∑ q ∈ highEnergyBand N, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2)
      ≤ ∑ _q ∈ highEnergyBand N, (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := sum_le_sum hpt
    _ = ((highEnergyBand N).card : ℝ) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) := by simp
    _ ≤ (C * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log N) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (high_energy_card_bound N hN) (Real.rpow_nonneg hx.le _)
    _ = ((N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 + η / 2 : ℝ)) * (C * Real.log N) := by ring
    _ = (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * (C * Real.log N) := by rw [hexp1]
    _ ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * ((N : ℝ) ^ (η / 2) / 4) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le _)
    _ = ((N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) * (N : ℝ) ^ (η / 2)) / 4 := by ring
    _ = _ := by rw [hexp2]

/-- At any amplitude threshold θ, having at least N^(101/60 - 2θ) reduced numerators
above N^θ forces the denominator energy to be at least N^(101/60). -/
theorem dense_bad_numerators_subset_high_energy (N : ℕ) (hN : 2 ≤ N) (θ : ℝ) (q : ℕ)
    (hq : q ∈ band N)
    (hdense : (N : ℝ) ^ (101 / 60 - 2 * θ : ℝ) ≤ ((badNumerators N θ q).card : ℝ)) :
    q ∈ highEnergyBand N := by
  classical
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine mem_filter.mpr ⟨hq, ?_⟩
  have hsq : ∀ b ∈ badNumerators N θ q,
      (N : ℝ) ^ (2 * θ) ≤ ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2 := by
    intro b hb
    have hgt : (N : ℝ) ^ θ < ‖expSum N mangoldt ((b : ℝ) / q)‖ := (mem_filter.mp hb).2
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hx.le θ) hgt.le 2
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
      show θ * (2 : ℕ) = 2 * θ by push_cast; ring] at h2
  have hsub :
      (∑ b ∈ badNumerators N θ q, ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2) ≤
        denominatorEnergy N q mangoldt :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexp : (N : ℝ) ^ (101 / 60 - 2 * θ : ℝ) * (N : ℝ) ^ (2 * θ) = (N : ℝ) ^ (101 / 60 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    (N : ℝ) ^ (101 / 60 : ℝ)
      = (N : ℝ) ^ (101 / 60 - 2 * θ : ℝ) * (N : ℝ) ^ (2 * θ) := hexp.symm
    _ ≤ ((badNumerators N θ q).card : ℝ) * (N : ℝ) ^ (2 * θ) :=
        mul_le_mul_of_nonneg_right hdense (Real.rpow_nonneg hx.le _)
    _ = ∑ _b ∈ badNumerators N θ q, (N : ℝ) ^ (2 * θ) := by simp
    _ ≤ ∑ b ∈ badNumerators N θ q, ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2 := sum_le_sum hsq
    _ ≤ _ := hsub

/-- Generalized threshold-dependent bad-numerator bound: strictly extends
Task62d5ff312e34770dc228a989 (θ = 3/4, exponent 11/60) to every θ. -/
theorem dense_bad_numerators_general (θ η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ (band N).filter (fun q =>
          (N : ℝ) ^ (101 / 60 - 2 * θ : ℝ) ≤ ((badNumerators N θ q).card : ℝ)),
        ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 4 := by
  obtain ⟨N₀, hN₀⟩ := high_energy_band_bound η hη
  refine ⟨N₀, ?_⟩
  intro N hN hN2 a ha
  have hsub :
      (band N).filter (fun q =>
        (N : ℝ) ^ (101 / 60 - 2 * θ : ℝ) ≤ ((badNumerators N θ q).card : ℝ)) ⊆
        highEnergyBand N := by
    intro q hq
    obtain ⟨hqB, hdense⟩ := mem_filter.mp hq
    exact dense_bad_numerators_subset_high_energy N hN2 θ q hqB hdense
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (hN₀ N hN hN2 a ha)

/-- All band moduli outside the hard-core spike set are unconditionally within
half of the target quadratic-mean budget. -/
theorem non_spike_energy_eventually (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      (∑ q ∈ band N \ spikeBand N a, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 := by
  classical
  let C : ℝ := (Real.pi + 1) * (Real.log 4 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨K₁, hK₁⟩ := dense_bad_numerators_general (3 / 4 : ℝ) η hη
  have hlogEv : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / (8 * C)) * ‖(N : ℝ) ^ η‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hη).bound (by positivity))
  have hpowEv : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℝ) ≤ (N : ℝ) ^ η :=
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 8)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hlogEv.and hpowEv)
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN₀ hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let Q₁ := (band N).filter (fun q => ‖expSum N mangoldt ((a q : ℝ) / q)‖ ≤ (N : ℝ) ^ (17 / 24 : ℝ))
  let Q₂ := (band N).filter (fun q =>
    ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q mangoldt)
  let Q₃ := (band N).filter (fun q =>
    (N : ℝ) ^ (101 / 60 - 2 * (3 / 4 : ℝ) : ℝ) ≤ ((badNumerators N (3 / 4 : ℝ) q).card : ℝ))
  have hcover : band N \ spikeBand N a ⊆ Q₁ ∪ (Q₂ ∪ Q₃) := by
    intro q hq
    obtain ⟨hqB, hnot⟩ := mem_sdiff.mp hq
    simp only [spikeBand, mem_filter, hqB, true_and, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2 | h3
    · exact mem_union_left _ (mem_filter.mpr ⟨hqB, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hqB, h2⟩))
    · refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hqB, ?_⟩))
      convert h3 using 2
      norm_num
  have hsum1 : (∑ q ∈ Q₁, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ (23 / 12 : ℝ) := by
    have hcard : (Q₁.card : ℝ) ≤ Real.sqrt N :=
      (show (Q₁.card : ℝ) ≤ ((band N).card : ℝ) by exact_mod_cast card_le_card (filter_subset _ _)).trans
        (band_card_le_sqrt N)
    calc
      _ ≤ ∑ _q ∈ Q₁, ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        sum_le_sum (fun q hq => pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hq).2 2)
      _ = (Q₁.card : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by simp
      _ ≤ Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, sq]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hsum2 :
      (∑ q ∈ Q₂, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
        C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N :=
    small_share_energy_general N a mangoldt Q₂ hN (filter_subset _ _) (band_total_mangoldt N hN)
      (fun q hq => (mem_filter.mp hq).2)
  have hsum3 :
      (∑ q ∈ Q₃, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
        (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 4 :=
    hK₁ N (by omega) hN a ha
  obtain ⟨hl, hp⟩ := hK₂ N (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hl
  have hClog : C * Real.log N ≤ (N : ℝ) ^ η / 8 := by
    calc
      C * Real.log N ≤ C * ((1 / (8 * C)) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hl hC.le
      _ = _ := by field_simp
  have h1cap : (N : ℝ) ^ (23 / 12 : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 8 := by
    rw [Real.rpow_add hx]
    have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.le (23 / 12 : ℝ))
    linarith
  have h2cap : C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 8 := by
    rw [Real.rpow_add hx]
    calc
      C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N
        = (N : ℝ) ^ (23 / 12 : ℝ) * (C * Real.log N) := by ring
      _ ≤ (N : ℝ) ^ (23 / 12 : ℝ) * ((N : ℝ) ^ η / 8) :=
        mul_le_mul_of_nonneg_left hClog (Real.rpow_nonneg hx.le _)
      _ = _ := by ring
  have hunion :
      (∑ q ∈ band N \ spikeBand N a, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
        (∑ q ∈ Q₁, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ Q₂, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ Q₃, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) := by
    calc
      _ ≤ ∑ q ∈ Q₁ ∪ (Q₂ ∪ Q₃), ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => sq_nonneg _)
      _ ≤ (∑ q ∈ Q₁, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) +
          (∑ q ∈ Q₂ ∪ Q₃, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) :=
        finset_sum_union_le Q₁ (Q₂ ∪ Q₃) _ (fun _ => sq_nonneg _)
      _ ≤ _ := by
        linarith only [finset_sum_union_le Q₂ Q₃
          (fun q => ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) (fun _ => sq_nonneg _)]
  linarith only [hunion, hsum1, hsum2, hsum3, h1cap, h2cap]

/-- Controlling the hard-core spike subset implies the exact frozen
WorstNumeratorQuadraticMean target. -/
theorem spike_reduction_to_frozen
    (hSpike : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ spikeBand N a, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  dsimp only
  intro η hη
  obtain ⟨K₁, h₁⟩ := non_spike_energy_eventually η hη
  obtain ⟨K₂, h₂⟩ := hSpike η hη
  refine ⟨max K₁ K₂, ?_⟩
  intro N hK hN a ha
  change energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)
  have hsub : spikeBand N a ⊆ band N := filter_subset _ _
  have hsplit :
      energy N a mangoldt =
        (∑ q ∈ band N \ spikeBand N a, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ spikeBand N a, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) :=
    (sum_sdiff hsub).symm
  rw [hsplit]
  linarith only [h₁ N (by omega) hN a ha, h₂ N (by omega) hN a ha]

/-- Direct composition with Goldbach Desk verified cut Task62d5ff312e34770dc228a989:
bounding the sparse bad-numerator subset (fewer than N^(11/60) numerators above
N^(3/4)) by half the target budget implies the exact frozen target. -/
theorem sparse_bad_34_of_task62
    (hSparse : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ (band N).filter (fun q =>
            ((badNumerators N (3 / 4 : ℝ) q).card : ℝ) < (N : ℝ) ^ (11 / 60 : ℝ)),
          ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
            (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  classical
  dsimp only
  intro η hη
  obtain ⟨K₁, h₁⟩ := Conjectures.Cuts.Task62d5ff312e34770dc228a989 η hη
  obtain ⟨K₂, h₂⟩ := hSparse η hη
  refine ⟨max K₁ K₂, ?_⟩
  intro N hK hN a ha
  have hB (q : ℕ) :
      (∑ r ∈ range q, if r.Coprime q ∧ (N : ℝ) ^ (3 / 4 : ℝ) <
          ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (m : ℝ) * ((r : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖
        then (1 : ℝ) else 0) = ((badNumerators N (3 / 4 : ℝ) q).card : ℝ) := by
    rw [badNumerators, numerators, filter_filter, sum_boole]
    rfl
  have hdense :
      (∑ q ∈ (band N).filter (fun q =>
          (N : ℝ) ^ (11 / 60 : ℝ) ≤ ((badNumerators N (3 / 4 : ℝ) q).card : ℝ)),
        ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
          (N : ℝ) ^ ((23 : ℝ) / 12 + η) / 2 := by
    have ht := h₁ N (by omega) hN a ha
    have hset :
        (band N).filter (fun q =>
          (N : ℝ) ^ (11 / 60 : ℝ) ≤ ((badNumerators N (3 / 4 : ℝ) q).card : ℝ)) =
        (band N).filter (fun q =>
          (N : ℝ) ^ (11 / 60 : ℝ) ≤
            ∑ r ∈ range q, if r.Coprime q ∧ (N : ℝ) ^ (3 / 4 : ℝ) <
              ‖∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * (m : ℝ) * ((r : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖
              then (1 : ℝ) else 0) := by
      ext q
      simp only [mem_filter, hB]
    rw [hset]
    exact ht
  have hsp := h₂ N (by omega) hN a ha
  have hpart :
      energy N a mangoldt =
        (∑ q ∈ (band N).filter (fun q =>
            (N : ℝ) ^ (11 / 60 : ℝ) ≤ ((badNumerators N (3 / 4 : ℝ) q).card : ℝ)),
          ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) +
        (∑ q ∈ (band N).filter (fun q =>
            ((badNumerators N (3 / 4 : ℝ) q).card : ℝ) < (N : ℝ) ^ (11 / 60 : ℝ)),
          ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) := by
    unfold energy
    have hnot :
        (band N).filter (fun q =>
          ((badNumerators N (3 / 4 : ℝ) q).card : ℝ) < (N : ℝ) ^ (11 / 60 : ℝ)) =
        (band N).filter (fun q =>
          ¬ ((N : ℝ) ^ (11 / 60 : ℝ) ≤ ((badNumerators N (3 / 4 : ℝ) q).card : ℝ))) := by
      ext q
      simp only [mem_filter, not_le]
    rw [hnot, sum_filter_add_sum_filter_not]
  change energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)
  rw [hpart]
  linarith only [hdense, hsp]

/-- Every modulus in spikeBand exhibits an amplitude spike exceeding its own
modulus RMS squared by a factor greater than (1/4) N^(5/12). -/
theorem spike_rms_excess (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) (q : ℕ)
    (hq : q ∈ spikeBand N a) :
    ((1 : ℝ) / 4) * (N : ℝ) ^ (5 / 12 : ℝ) *
        (denominatorEnergy N q mangoldt / (q.totient : ℝ)) <
      ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqB : q ∈ band N := (mem_filter.mp hq).1
  have hshare := (mem_filter.mp hq).2.2.1
  have hp : q.Prime := (mem_filter.mp hqB).2.1
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
  have hpow : (N : ℝ) ^ (-(1 / 12 : ℝ)) * Real.sqrt N = (N : ℝ) ^ (5 / 12 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hcoef :
      ((1 : ℝ) / 4) * (N : ℝ) ^ (5 / 12 : ℝ) / (q.totient : ℝ) ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) := by
    apply (div_le_iff₀ hphi).2
    calc
      ((1 : ℝ) / 4) * (N : ℝ) ^ (5 / 12 : ℝ)
        = (N : ℝ) ^ (-(1 / 12 : ℝ)) * (Real.sqrt N / 4) := by rw [← hpow]; ring
      _ ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith only [band_totient hqB]) (Real.rpow_nonneg hx.le _)
  calc
    ((1 : ℝ) / 4) * (N : ℝ) ^ (5 / 12 : ℝ) * (denominatorEnergy N q mangoldt / (q.totient : ℝ))
      = (((1 : ℝ) / 4) * (N : ℝ) ^ (5 / 12 : ℝ) / (q.totient : ℝ)) * denominatorEnergy N q mangoldt := by
        ring
    _ ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q mangoldt :=
      mul_le_mul_of_nonneg_right hcoef (denominatorEnergy_nonneg ..)
    _ < _ := hshare

/-- At any modulus in spikeBand, at most N^(1/12) reduced numerators can reach or
exceed the chosen numerator amplitude. -/
theorem spike_bad_count_le (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) (q : ℕ)
    (hq : q ∈ spikeBand N a) :
    (((numerators q).filter (fun b : ℕ =>
      ‖expSum N mangoldt ((a q : ℝ) / q)‖ ≤ ‖expSum N mangoldt ((b : ℝ) / q)‖)).card : ℝ) ≤
      (N : ℝ) ^ (1 / 12 : ℝ) := by
  classical
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let B := (numerators q).filter (fun b : ℕ =>
    ‖expSum N mangoldt ((a q : ℝ) / q)‖ ≤ ‖expSum N mangoldt ((b : ℝ) / q)‖)
  let R := (N : ℝ) ^ (1 / 12 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hx _
  have hshare : denominatorEnergy N q mangoldt < R * ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 := by
    have hs := (mem_filter.mp hq).2.2.1
    have hmul := mul_lt_mul_of_pos_left hs hR
    have hcan : R * (N : ℝ) ^ (-(1 / 12 : ℝ)) = 1 := by
      dsimp only [R]
      rw [← Real.rpow_add hx]
      norm_num
    calc
      denominatorEnergy N q mangoldt
        = (R * (N : ℝ) ^ (-(1 / 12 : ℝ))) * denominatorEnergy N q mangoldt := by rw [hcan, one_mul]
      _ = R * ((N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q mangoldt) := by ring
      _ < R * ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 := hmul
  by_cases hne : B.Nonempty
  · have htot : (∑ b ∈ B, ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2) ≤ denominatorEnergy N q mangoldt :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hlt : (B.card : ℝ) * denominatorEnergy N q mangoldt < R * denominatorEnergy N q mangoldt := by
      calc
        _ = ∑ _b ∈ B, denominatorEnergy N q mangoldt := by simp
        _ < ∑ b ∈ B, R * ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2 := by
          apply sum_lt_sum_of_nonempty hne
          intro b hb
          have hge := (mem_filter.mp hb).2
          exact hshare.trans_le (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hge 2) hR.le)
        _ = R * ∑ b ∈ B, ‖expSum N mangoldt ((b : ℝ) / q)‖ ^ 2 := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left htot hR.le
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h.le (denominatorEnergy_nonneg ..))) hlt
  · change (B.card : ℝ) ≤ R
    simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hR.le

/-! ### Pillar 2: Character expansion, fourth moment, and localized spike-dispersion reduction -/

private theorem mem_evenNonprincipal {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ evenNonprincipal q ↔ χ.Even ∧ χ ≠ 1 := by
  classical
  simp [evenNonprincipal]

private theorem prime_primitive {q : ℕ} (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rcases (Nat.dvd_prime hq).1 χ.conductor_dvd_level with h | h
  · exact (hχ (χ.eq_one_iff_conductor_eq_one.2 h)).elim
  · exact h

private theorem split_char_sum {A : Type*} [AddCommMonoid A] (q : ℕ)
    (F : DirichletCharacter ℂ q → A) (hF : ∀ χ, χ.Odd → F χ = 0) :
    (∑ χ : DirichletCharacter ℂ q, F χ) = F 1 + ∑ χ ∈ evenNonprincipal q, F χ := by
  classical
  have hdis : Disjoint ({1} : Finset (DirichletCharacter ℂ q)) (evenNonprincipal q) := by
    simp [evenNonprincipal]
  have hs : (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ χ ∈ ({1} ∪ evenNonprincipal q), F χ := by
    symm
    apply sum_subset (subset_univ _)
    intro χ _ hχ
    have hn : χ ≠ 1 := by
      rintro rfl
      exact hχ (mem_union_left _ (mem_singleton_self _))
    have hne : ¬χ.Even := fun he => hχ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he, hn⟩))
    exact hF χ (χ.even_or_odd.resolve_left hne)
  rw [hs, sum_union hdis, sum_singleton]

private theorem atUnit_phase (N q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    primeAtUnit N q u = ∑ p ∈ primesBelow N, (Real.log p : ℂ) *
      ZMod.stdAddChar ((p : ZMod q) * (u : ZMod q)) := by
  rw [primeAtUnit, expSum, primesBelow, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · have hu : (p : ZMod q) * (u : ZMod q) = (p : ZMod q) * ((u.val.val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]
    rw [hu, stdAddChar_mul_eq_Ex]
    simp only [primeWeight, hp, ite_true, mangoldt, ArithmeticFunction.vonMangoldt_apply_prime hp,
      Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex, mul_assoc]
  · simp [primeWeight, hp]

private theorem square_atUnit (N q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N, (Real.log r : ℂ) * (Real.log p : ℂ) *
        ZMod.stdAddChar (((p : ZMod q) - (r : ZMod q)) * (u : ZMod q)) := by
  have phaseStar (x : ZMod q) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    change star (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, atUnit_phase]
  change star (∑ p ∈ primesBelow N, (Real.log p : ℂ) *
    ZMod.stdAddChar ((p : ZMod q) * (u : ZMod q))) * _ = _
  rw [star_sum, Finset.sum_mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro p _
  rw [star_mul, phaseStar, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

private theorem primeDifferences_odd (N q : ℕ) {χ : DirichletCharacter ℂ q} (hχ : χ.Odd) :
    primeDifferences N q χ = 0 := by
  have hpair (r p : ℕ) : (Real.log p : ℂ) * (Real.log r : ℂ) *
      χ ((r : ZMod q) - (p : ZMod q)) =
      -((Real.log r : ℂ) * (Real.log p : ℂ) * χ ((p : ZMod q) - (r : ZMod q))) := by
    rw [← neg_sub (p : ZMod q) (r : ZMod q), hχ.eval_neg]
    ring
  have hx : primeDifferences N q χ = -primeDifferences N q χ := by
    unfold primeDifferences
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl (fun p _ => hpair r p)
  linear_combination (1 / 2 : ℂ) * hx

private theorem coefficient_eq_gauss (N q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    coefficient N q χ = gaussSum χ ZMod.stdAddChar * primeDifferences N q χ⁻¹ := by
  classical
  have hu (d : ZMod q) :
      (∑ u : (ZMod q)ˣ, χ (u : ZMod q) * ZMod.stdAddChar (d * (u : ZMod q))) =
        χ⁻¹ d * gaussSum χ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q, χ x * ZMod.stdAddChar (d * x) := sum_units_eq_sum_residues χ _
      _ = gaussSum χ (ZMod.stdAddChar.mulShift d) := by simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ d
  unfold coefficient unitCharSum
  simp_rw [square_atUnit, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, r]
    rw [Finset.sum_comm]
  have rearrange (r p : ℕ) (u : (ZMod q)ˣ) : (Real.log r : ℂ) * (Real.log p : ℂ) *
      ZMod.stdAddChar (((p : ZMod q) - (r : ZMod q)) * (u : ZMod q)) * χ (u : ZMod q) =
      ((Real.log r : ℂ) * (Real.log p : ℂ)) *
        (χ (u : ZMod q) * ZMod.stdAddChar (((p : ZMod q) - (r : ZMod q)) * (u : ZMod q))) := by ring
  simp_rw [rearrange, ← Finset.mul_sum, hu]
  rw [primeDifferences, Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  ring

private theorem coefficient_odd (N q : ℕ) (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ.Odd) : coefficient N q χ = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hn : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ q)
      ⟨DirichletCharacter.even_one, hχ⟩
  have hinv : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hχ, inv_neg, inv_one]
  rw [coefficient_eq_gauss N q (prime_primitive hq hn), primeDifferences_odd N q hinv, mul_zero]

private theorem coefficient_one (N q : ℕ) [NeZero q] :
    coefficient N q 1 = (denominatorEnergy N q primeWeight : ℂ) := by
  calc
    _ = ∑ u : (ZMod q)ˣ, ((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ) := by
      unfold coefficient unitCharSum
      apply sum_congr rfl
      intro u _
      rw [MulChar.one_apply u.isUnit, mul_one]
    _ = _ := by
      have h : (∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 2) = denominatorEnergy N q primeWeight :=
        sum_units_val q (fun b => ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2)
      exact_mod_cast h

/-- Centered fourth-moment identity at a prime modulus. -/
theorem fourth_moment_identity (N q : ℕ) (hq : q.Prime) :
    (denominatorEnergy N q primeWeight) ^ 2 +
        (q : ℝ) * (∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 4 := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hnorm (χ : DirichletCharacter ℂ q) (hχ : χ ∈ evenNonprincipal q) :
      ‖coefficient N q χ‖ ^ 2 = (q : ℝ) * ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
    have hp := prime_primitive hq (mem_evenNonprincipal.mp hχ).2
    rw [coefficient_eq_gauss N q hp, norm_mul, mul_pow, norm_gaussSum_sq hp]
  have ht := charParseval_normSq (n := q) (fun u => ((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ))
  change (∑ χ : DirichletCharacter ℂ q, ‖coefficient N q χ‖ ^ 2) = _ at ht
  rw [split_char_sum q (fun χ => ‖coefficient N q χ‖ ^ 2)
    (fun χ hχ => by simp [coefficient_odd N q hq hχ]),
    coefficient_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (denominatorEnergy_nonneg ..), sum_congr rfl hnorm, ← mul_sum] at ht
  apply ht.trans
  congr 1
  apply sum_congr rfl
  intro u _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖primeAtUnit N q u‖)]
  ring

/-- On any prime modulus where the chosen numerator carries more than an N^(-1/12)
share of the prime denominator energy, the local dispersion dominates (1/4) of
the chosen fourth power. -/
theorem spike_fourth_moment_lower (N q b : ℕ) (hN : 512 ≤ N) (hq : q ∈ band N)
    (hb : b < q) (hcop : b.Coprime q)
    (hshare : (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
      ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2) :
    ((1 : ℝ) / 4) * ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 4 ≤
      ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
  classical
  have hp : q.Prime := (mem_filter.mp hq).2.1
  have : NeZero q := ⟨hp.ne_zero⟩
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let X : ℝ := ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2
  let D : ℝ := denominatorEnergy N q primeWeight
  have hD0 : 0 ≤ D := denominatorEnergy_nonneg N q primeWeight
  have hDlt : D < (N : ℝ) ^ (1 / 12 : ℝ) * X := by
    have hpos : 0 < (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hx _
    have hmul := mul_lt_mul_of_pos_left hshare hpos
    have hcan : (N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]
      norm_num
    calc
      D = ((N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (-(1 / 12 : ℝ))) * D := by rw [hcan, one_mul]
      _ = (N : ℝ) ^ (1 / 12 : ℝ) * ((N : ℝ) ^ (-(1 / 12 : ℝ)) * D) := by ring
      _ < _ := hmul
  have hDsq : D ^ 2 ≤ (N : ℝ) ^ (1 / 6 : ℝ) * X ^ 2 := by
    have h2 := pow_le_pow_left₀ hD0 hDlt.le 2
    have hrpow : ((N : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
      norm_num
    rwa [mul_pow, hrpow] at h2
  have hcube : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h512 : (8 : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by
      norm_num
      exact_mod_cast hN
    have hpow := Real.rpow_le_rpow (by positivity) h512 (by positivity : (0 : ℝ) ≤ 1 / 3)
    have h8 : ((8 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 8 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h8] at hpow
  have hsixth : 2 * (N : ℝ) ^ (1 / 6 : ℝ) ≤ (q.totient : ℝ) := by
    have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      norm_num
    have h1 : 8 * (N : ℝ) ^ (1 / 6 : ℝ) ≤ Real.sqrt N := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hcube (Real.rpow_nonneg hx.le _)
    linarith only [h1, band_totient hq]
  have hDhalf : D ^ 2 ≤ ((q.totient : ℝ) / 2) * X ^ 2 := by
    refine hDsq.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg X))
    linarith only [hsixth]
  let u₀ : (ZMod q)ˣ := ZMod.unitOfCoprime b hcop
  have hu₀ : u₀.val.val = b := by
    have hcoe : (u₀ : ZMod q) = (b : ZMod q) := ZMod.coe_unitOfCoprime b hcop
    rw [hcoe, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  have hsingle : X ^ 2 ≤ ∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 4 := by
    have hmem : u₀ ∈ (univ : Finset (ZMod q)ˣ) := mem_univ u₀
    have hterm : ‖primeAtUnit N q u₀‖ ^ 4 = X ^ 2 := by
      dsimp only [primeAtUnit, X]
      rw [hu₀]
      ring
    rw [← hterm]
    exact single_le_sum (f := fun u : (ZMod q)ˣ => ‖primeAtUnit N q u‖ ^ 4)
      (fun u _ => by positivity) hmem
  have h4 := fourth_moment_identity N q hp
  have hphi2 : (q : ℝ) ≤ 2 * (q.totient : ℝ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hmul : ((q.totient : ℝ) / 2) * X ^ 2 ≤
      (q : ℝ) * ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
    have hqtot0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
    have h4le : (q.totient : ℝ) * X ^ 2 ≤
        D ^ 2 + (q : ℝ) * ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
      rw [h4]
      exact mul_le_mul_of_nonneg_left hsingle hqtot0
    linarith only [h4le, hDhalf]
  have hmain : (q : ℝ) * (((1 : ℝ) / 4) * X ^ 2) ≤
      (q : ℝ) * ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
    refine le_trans ?_ hmul
    have : (q : ℝ) * ((1 : ℝ) / 4) ≤ (q.totient : ℝ) / 2 := by linarith only [hphi2]
    nlinarith only [this, sq_nonneg X]
  have hfin := le_of_mul_le_mul_left hmain hqpos
  have hXsq : X ^ 2 = ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 4 := by dsimp [X]; ring
  rwa [hXsq] at hfin

/-- Localized fourth-moment reduction at any amplitude threshold V > 0:
only the spike moduli above V enter the dispersion sum. -/
theorem localized_prime_spike_energy_le (N : ℕ) (hN : 512 ≤ N) (a : ℕ → ℕ) (ha : reduced a)
    (V : ℝ) (hV : 0 < V) :
    let Q := (band N).filter (fun q =>
      V ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ∧
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
        ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2)
    (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) ≤
      (4 / V ^ 2) * ∑ q ∈ Q, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
  dsimp only
  let Q := (band N).filter (fun q =>
    V ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ∧
    (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
      ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hqB, hVle, hshare⟩ := mem_filter.mp hq
  have hp := (mem_filter.mp hqB).2.1
  obtain ⟨hlt, hcop⟩ := ha q hp
  have h4 := spike_fourth_moment_lower N q (a q) hN hqB hlt hcop hshare
  have hVsq : V ^ 2 ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 :=
    pow_le_pow_left₀ hV.le hVle 2
  have hsqpos : 0 < V ^ 2 := sq_pos_of_pos hV
  have h4pow : V ^ 2 * ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 ≤
      ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 4 := by
    calc
      V ^ 2 * ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2
        ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 *
          ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hVsq (sq_nonneg _)
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqpos]
  linarith only [h4, h4pow]

/-- Above amplitude N^(3/4), localized dispersion only needs exponent 41/12 (saving
N^(1/12) relative to the global 10/3 dispersion threshold). -/
theorem high_amplitude_spike_dispersion_bound (N : ℕ) (hN : 512 ≤ N) (a : ℕ → ℕ) (ha : reduced a) :
    let Q := (band N).filter (fun q =>
      (N : ℝ) ^ (3 / 4 : ℝ) ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ∧
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
        ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2)
    (∑ q ∈ Q, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) ≤
      4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) *
        ∑ q ∈ Q, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hV : 0 < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have h := localized_prime_spike_energy_le N hN a ha ((N : ℝ) ^ (3 / 4 : ℝ)) hV
  have hcoef : 4 / ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
      show (3 / 4 : ℝ) * (2 : ℕ) = (3 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, div_eq_mul_inv]
  simpa only [hcoef] using h

/-- Bounding dispersion only on the prime spike subset suffices for the exact
frozen WorstNumeratorQuadraticMean target. -/
theorem localized_spike_dispersion_suffices
    (hLoc : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ primeSpikeBand N a, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2) ≤
          (N : ℝ) ^ ((10 : ℝ) / 3 + ε)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  classical
  dsimp only
  intro η hη
  let C : ℝ := (Real.pi + 1) * (Real.log 4 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K₁, h₁⟩ := hLoc δ hδ
  obtain ⟨K₂, h₂⟩ := higherPower_eventually
  have hlogEv : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / C) * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hδ).bound (by positivity))
  have hpowEv : ∀ᶠ N : ℕ in Filter.atTop, (14 : ℝ) ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 14)
  obtain ⟨K₃, h₃⟩ := Filter.eventually_atTop.mp (hlogEv.and hpowEv)
  refine ⟨max (max (max K₁ K₂) K₃) 512, ?_⟩
  intro N hK hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let Q₁ := (band N).filter (fun q => ‖expSum N primeWeight ((a q : ℝ) / q)‖ ≤ (N : ℝ) ^ (17 / 24 : ℝ))
  let Q₂ := (band N).filter (fun q =>
    ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight)
  let Q₃ := primeSpikeBand N a
  have hcover : band N ⊆ Q₁ ∪ (Q₂ ∪ Q₃) := by
    intro q hqB
    by_cases h1 : ‖expSum N primeWeight ((a q : ℝ) / q)‖ ≤ (N : ℝ) ^ (17 / 24 : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hqB, h1⟩)
    · by_cases h2 : ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 ≤
          (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hqB, h2⟩))
      · exact mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨hqB, lt_of_not_ge h1, lt_of_not_ge h2⟩))
  have hsum1 : (∑ q ∈ Q₁, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ (23 / 12 : ℝ) := by
    have hcard : (Q₁.card : ℝ) ≤ Real.sqrt N :=
      (show (Q₁.card : ℝ) ≤ ((band N).card : ℝ) by exact_mod_cast card_le_card (filter_subset _ _)).trans
        (band_card_le_sqrt N)
    calc
      _ ≤ ∑ _q ∈ Q₁, ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        sum_le_sum (fun q hq => pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hq).2 2)
      _ = (Q₁.card : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by simp
      _ ≤ Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, sq]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hsum2 :
      (∑ q ∈ Q₂, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) ≤
        C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N :=
    small_share_energy_general N a primeWeight Q₂ hN (filter_subset _ _) (band_total_prime N hN)
      (fun q hq => (mem_filter.mp hq).2)
  have hsum3 :
      (∑ q ∈ Q₃, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) ≤
        4 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    have hV : 0 < (N : ℝ) ^ (17 / 24 : ℝ) := Real.rpow_pos_of_pos hx _
    have hloc := h₁ N (by omega) hN a ha
    have hVsq : ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 = (N : ℝ) ^ (17 / 12 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
      norm_num
    have hsub3 : Q₃ ⊆ (band N).filter (fun q =>
        (N : ℝ) ^ (17 / 24 : ℝ) ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ∧
        (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q primeWeight <
          ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) := by
      intro q hq
      obtain ⟨hqB, hlt, hsh⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqB, hlt.le, hsh⟩
    have hQ3_eq :
        ∑ q ∈ Q₃, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 ≤
          (4 / (N : ℝ) ^ (17 / 12 : ℝ)) *
            ∑ q ∈ Q₃, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      obtain ⟨hqB, hlt, hsh⟩ := mem_filter.mp hq
      have hp := (mem_filter.mp hqB).2.1
      obtain ⟨ha1, ha2⟩ := ha q hp
      have h4 := spike_fourth_moment_lower N q (a q) (by omega) hqB ha1 ha2 hsh
      have hsq : (N : ℝ) ^ (17 / 12 : ℝ) ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 := by
        rw [← hVsq]
        exact pow_le_pow_left₀ hV.le hlt.le 2
      have h4pow : (N : ℝ) ^ (17 / 12 : ℝ) * ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 ≤
          ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 4 := by
        calc
          _ ≤ ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 *
              ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = _ := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
      linarith only [h4, h4pow]
    have hpow : (N : ℝ) ^ ((10 : ℝ) / 3 + δ) / (N : ℝ) ^ (17 / 12 : ℝ) =
        (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
      rw [← Real.rpow_sub hx]
      congr 1
      ring
    calc
      (∑ q ∈ Q₃, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2)
        ≤ (4 / (N : ℝ) ^ (17 / 12 : ℝ)) * (N : ℝ) ^ ((10 : ℝ) / 3 + δ) :=
          hQ3_eq.trans (mul_le_mul_of_nonneg_left hloc (by positivity))
      _ = 4 * ((N : ℝ) ^ ((10 : ℝ) / 3 + δ) / (N : ℝ) ^ (17 / 12 : ℝ)) := by ring
      _ = _ := by rw [hpow]
  obtain ⟨hl, hp⟩ := h₃ N (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hl
  have hClog : C * Real.log N ≤ (N : ℝ) ^ δ := by
    calc
      C * Real.log N ≤ C * ((1 / C) * (N : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hl hC.le
      _ = _ := by field_simp
  have hmono : (N : ℝ) ^ (23 / 12 : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsum2' : C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    rw [Real.rpow_add hx]
    calc
      C * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N
        = (N : ℝ) ^ (23 / 12 : ℝ) * (C * Real.log N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hClog (Real.rpow_nonneg hx.le _)
  have hprime : energy N a primeWeight ≤ 6 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by
    have hunion :
        energy N a primeWeight ≤
          (∑ q ∈ Q₁, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) +
          (∑ q ∈ Q₂, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) +
          (∑ q ∈ Q₃, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) := by
      unfold energy
      calc
        _ ≤ ∑ q ∈ Q₁ ∪ (Q₂ ∪ Q₃), ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => sq_nonneg _)
        _ ≤ (∑ q ∈ Q₁, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) +
            (∑ q ∈ Q₂ ∪ Q₃, ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) :=
          finset_sum_union_le Q₁ (Q₂ ∪ Q₃) _ (fun _ => sq_nonneg _)
        _ ≤ _ := by
          linarith only [finset_sum_union_le Q₂ Q₃
            (fun q => ‖expSum N primeWeight ((a q : ℝ) / q)‖ ^ 2) (fun _ => sq_nonneg _)]
    linarith only [hunion, hsum1, hsum2, hsum3, hmono, hsum2']
  have hpower : energy N a higherPowerWeight ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) :=
    (h₂ N (by omega) hN a ha).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (7 / 4 : ℝ) ≤ (23 : ℝ) / 12 + δ))
  change energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)
  calc
    energy N a mangoldt
      ≤ 2 * energy N a primeWeight + 2 * energy N a higherPowerWeight :=
        energy_le_prime_and_higherPower N a
    _ ≤ 14 * (N : ℝ) ^ ((23 : ℝ) / 12 + δ) := by linarith only [hprime, hpower]
    _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ ((23 : ℝ) / 12 + δ) :=
        mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; dsimp [δ]; ring

/-! ### Pillar 3: Odd-gap elimination and middle-window even-gap reduction -/

private theorem band_char_sieve (N H : ℕ) (hH : H ≤ N) (c : ℕ → ℂ) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖charSum c 1 H q χ‖ ^ 2) ≤
      ((Real.pi + 1) * N) * ∑ h ∈ Ico 1 (1 + H), ‖c h‖ ^ 2 := by
  classical
  let F := fun q : ℕ => ((q : ℝ) / q.totient) * ∑ χ ∈ primChars q, ‖charSum c 1 H q χ‖ ^ 2
  have hlarge : (∑ q ∈ Icc 1 N.sqrt, F q) ≤
      (Real.pi * H + (N.sqrt : ℝ) ^ 2) * ∑ h ∈ Ico 1 (1 + H), ‖c h‖ ^ 2 := by
    rw [← sum_range_add_one]
    simpa only [F, primChars, sum_filter, charSum, Nat.cast_add, Nat.cast_one] using
      Conjectures.Goldbach.MultiplicativeLargeSieve 1 H N.sqrt c
  calc
    _ ≤ ∑ q ∈ band N, F q := by
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      have hsub : evenNonprincipal q ⊆ primChars q := by
        intro χ hχ
        exact mem_filter.mpr ⟨mem_univ _, prime_primitive hp (mem_evenNonprincipal.mp hχ).2⟩
      have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => sq_nonneg ‖charSum c 1 H q χ‖)).trans
      exact le_mul_of_one_le_left (sum_nonneg (fun _ _ => sq_nonneg _))
        ((one_le_div ht).2 (by exact_mod_cast Nat.totient_le q))
    _ ≤ ∑ q ∈ Icc 1 N.sqrt, F q := by
      apply sum_le_sum_of_subset_of_nonneg (band_subset N)
      intro q _ _
      dsimp only [F]
      exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ _ := hlarge
    _ ≤ _ := by
      have hs : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
      have hh : (H : ℝ) ≤ N := by exact_mod_cast hH
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
      linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

private theorem real_char_norm_inv (c : ℕ → ℝ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖charSum (fun h => (c h : ℂ)) 1 N q χ⁻¹‖ = ‖charSum (fun h => (c h : ℂ)) 1 N q χ‖ := by
  have he : star (charSum (fun h => (c h : ℂ)) 1 N q χ) =
      charSum (fun h => (c h : ℂ)) 1 N q χ⁻¹ := by
    unfold charSum
    rw [star_sum]
    apply sum_congr rfl
    intro h _
    rw [star_mul, MulChar.star_apply', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [← he, norm_star]

private theorem gapWeight_nonneg (N h : ℕ) : 0 ≤ gapWeight N h := by
  apply sum_nonneg
  intro r hr
  have hp1 : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
  have hp2 : (r + h).Prime := (mem_filter.mp (mem_filter.mp hr).2).2
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1.one_le))
    (Real.log_nonneg (by exact_mod_cast hp2.one_le))

private theorem gapWeight_span (N h : ℕ) (hN : 2 ≤ N) :
    ‖(gapWeight N h : ℂ)‖ ≤ ((N - h : ℕ) : ℝ) * Real.log N ^ 2 := by
  let B := (primesBelow N).filter (fun r => r + h ∈ primesBelow N)
  have hlog (p : ℕ) (hp : p ∈ primesBelow N) : 0 ≤ Real.log p ∧ Real.log p ≤ Real.log N := by
    obtain ⟨hm, hprime⟩ := mem_filter.mp hp
    have hlt : p < N := mem_range.mp hm
    exact ⟨Real.log_nonneg (by exact_mod_cast hprime.one_le),
      Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hlt.le)⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gapWeight_nonneg N h)]
  have hcard : B.card ≤ N - h := by
    calc
      _ ≤ (range (N - h)).card := by
        apply card_le_card
        intro r hr
        have ht : r + h < N := mem_range.mp (mem_filter.mp (mem_filter.mp hr).2).1
        exact mem_range.mpr (by omega)
      _ = _ := card_range _
  have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ _r ∈ B, Real.log N ^ 2 := by
      apply sum_le_sum
      intro r hr
      obtain ⟨h1, h2⟩ := mem_filter.mp hr
      rw [sq]
      exact mul_le_mul (hlog _ h1).2 (hlog _ h2).2 (hlog _ h2).1 hln
    _ = (B.card : ℝ) * Real.log N ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Every odd prime gap comes solely from the prime pair (2, 2 + h), so its
weight is bounded by log 2 * log N rather than N * log^2 N. -/
theorem odd_gapWeight_le (N h : ℕ) (hN : 2 ≤ N) (hodd : Nat.mod h 2 = 1) :
    0 ≤ gapWeight N h ∧ gapWeight N h ≤ Real.log 2 * Real.log N := by
  refine ⟨gapWeight_nonneg N h, ?_⟩
  let B := (primesBelow N).filter (fun r => r + h ∈ primesBelow N)
  have hsub : B ⊆ {2} := by
    intro r hr
    have hp1 : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
    have hp2 : (r + h).Prime := (mem_filter.mp (mem_filter.mp hr).2).2
    rw [mem_singleton]
    rcases hp1.eq_two_or_odd with rfl | hrodd
    · rfl
    · exfalso
      have hheq : 2 * (h / 2) + 1 = h := (nat_mod_two_eq_one_iff h).mp hodd
      have hreq : 2 * (r / 2) + 1 = r := (nat_mod_two_eq_one_iff r).mp hrodd
      have heven : 2 ∣ r + h := ⟨r / 2 + h / 2 + 1, by omega⟩
      have hge3 : 3 ≤ r + h := by
        have := hp1.two_le
        omega
      rcases (Nat.dvd_prime hp2).mp heven with h21 | h2eq
      · omega
      · omega
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  by_cases h2 : 2 ∈ B
  · have hBeq : B = {2} := subset_antisymm hsub (singleton_subset_iff.mpr h2)
    have hlt : 2 + h < N := mem_range.mp (mem_filter.mp (mem_filter.mp h2).2).1
    have hlog : Real.log ((2 + h : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
    change (∑ r ∈ B, Real.log r * Real.log (r + h : ℕ)) ≤ Real.log 2 * Real.log N
    rw [hBeq, sum_singleton]
    exact mul_le_mul_of_nonneg_left hlog hlog2
  · have hBeq : B = ∅ := eq_empty_of_forall_notMem (fun r hr => by
      have hr2 : r = 2 := mem_singleton.mp (hsub hr)
      subst hr2
      exact h2 hr)
    change (∑ r ∈ B, Real.log r * Real.log (r + h : ℕ)) ≤ Real.log 2 * Real.log N
    rw [hBeq, sum_empty]
    exact mul_nonneg hlog2 hlogN

/-- The total dispersion over all odd prime gaps is O(N^2 log^2 N), saving
N^(4/3) below the N^(10/3) target. -/
theorem odd_gap_dispersion_bound (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
      ‖2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2) ≤
      4 * (Real.pi + 1) * (Real.log 2) ^ 2 * (N : ℝ) ^ 2 * (Real.log N) ^ 2 := by
  have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2 =
        4 * ‖charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ‖ ^ 2 := by
    rw [norm_mul, real_char_norm_inv]
    norm_num
    ring
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hcoeff :
      (∑ h ∈ Ico 1 (1 + N), ‖(oddGapWeight N h : ℂ)‖ ^ 2) ≤
        (N : ℝ) * (Real.log 2 * Real.log N) ^ 2 := by
    calc
      _ ≤ ∑ _h ∈ Ico 1 (1 + N), (Real.log 2 * Real.log N) ^ 2 := by
        apply sum_le_sum
        intro h _
        by_cases hodd : Nat.mod h 2 = 1
        · obtain ⟨h0, hle⟩ := odd_gapWeight_le N h hN hodd
          rw [oddGapWeight, ite_eq_left hodd, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg h0]
          exact pow_le_pow_left₀ h0 hle 2
        · simp [oddGapWeight, hodd]
          exact sq_nonneg _
      _ = (N : ℝ) * (Real.log 2 * Real.log N) ^ 2 := by simp
  calc
    _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ‖ ^ 2 := by
      simp_rw [hfactor, mul_sum]
    _ ≤ 4 * (((Real.pi + 1) * N) * ∑ h ∈ Ico 1 (1 + N), ‖(oddGapWeight N h : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (band_char_sieve N N le_rfl _) (by norm_num)
    _ ≤ 4 * (((Real.pi + 1) * N) * ((N : ℝ) * (Real.log 2 * Real.log N) ^ 2)) := by gcongr
    _ = _ := by ring

private theorem primeDifferences_eq_two_charSum_gapWeight (N q : ℕ) (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (he : χ.Even) :
    primeDifferences N q χ = 2 * charSum (fun h => (gapWeight N h : ℂ)) 1 N q χ := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let P := primesBelow N
  let pairTerm := fun r p : ℕ =>
    (Real.log r : ℂ) * (Real.log p : ℂ) * χ ((p : ZMod q) - (r : ZMod q))
  have hchar :
      charSum (fun h => (gapWeight N h : ℂ)) 1 N q χ =
        ∑ r ∈ P, ∑ p ∈ P, if r < p then pairTerm r p else 0 := by
    have hw (h : ℕ) : (gapWeight N h : ℂ) =
        ∑ r ∈ P.filter (fun r => r + h ∈ P), (Real.log r : ℂ) * (Real.log (r + h : ℕ) : ℂ) := by
      dsimp only [gapWeight, P]
      push_cast
      rfl
    calc
      _ = ∑ h ∈ Ico 1 (1 + N), ∑ r ∈ P,
          if r + h ∈ P then (Real.log r : ℂ) * (Real.log (r + h : ℕ) : ℂ) * χ (h : ZMod q) else 0 := by
        unfold charSum
        apply sum_congr rfl
        intro h _
        dsimp only
        rw [hw h, sum_mul, sum_filter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter, ← sum_filter]
        refine sum_bij (fun h _ => r + h) ?_ ?_ ?_ ?_
        · intro h hh
          obtain ⟨hi, hp⟩ := mem_filter.mp hh
          obtain ⟨hl, _⟩ := mem_Ico.mp hi
          exact mem_filter.mpr ⟨hp, by omega⟩
        · intro h _ k _ hk
          exact Nat.add_left_cancel hk
        · intro p hp
          obtain ⟨hm, hl⟩ := mem_filter.mp hp
          have hpN : p < N := mem_range.mp (mem_filter.mp hm).1
          have heq : r + (p - r) = p := by omega
          have hm' : r + (p - r) ∈ P := by rw [heq]; exact hm
          exact ⟨p - r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hm'⟩, heq⟩
        · intro h _
          simp only [pairTerm, Nat.cast_add, add_sub_cancel_left]
  have swap (r p : ℕ) : pairTerm p r = pairTerm r p := by
    dsimp only [pairTerm]
    rw [← neg_sub (p : ZMod q) (r : ZMod q), he.eval_neg]
    ring
  have hpair (r p : ℕ) :
      pairTerm r p = (if r < p then pairTerm r p else 0) + (if p < r then pairTerm p r else 0) := by
    rcases lt_trichotomy r p with hl | rfl | hl
    · simp [hl, hl.not_gt]
    · simp [pairTerm, MulChar.map_nonunit χ (not_isUnit_zero : ¬IsUnit (0 : ZMod q))]
    · simp [hl, hl.not_gt, swap p r]
  have hcomm :
      (∑ r ∈ P, ∑ p ∈ P, if p < r then pairTerm p r else 0) =
        ∑ r ∈ P, ∑ p ∈ P, if r < p then pairTerm r p else 0 := Finset.sum_comm
  unfold primeDifferences
  calc
    _ = ∑ r ∈ P, ∑ p ∈ P,
        ((if r < p then pairTerm r p else 0) + (if p < r then pairTerm p r else 0)) :=
      sum_congr rfl (fun r _ => sum_congr rfl (fun p _ => hpair r p))
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [hcomm, ← two_mul, hchar]

private theorem mass_transform_general (N q : ℕ) [NeZero q] (w : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) :
    unitCharSum (fun u => (signedClassMass N q w u : ℂ)) χ =
      ∑ h ∈ Ico 1 (1 + N), (w h : ℂ) * (χ (h : ZMod q) + χ (-(h : ZMod q))) := by
  classical
  have hm (x : ZMod q) : (signedClassMass N q w x : ℂ) = ∑ h ∈ Ico 1 (1 + N),
      ((if (h : ZMod q) = x then (w h : ℂ) else 0) +
       (if -(h : ZMod q) = x then (w h : ℂ) else 0)) := by
    unfold signedClassMass
    push_cast
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp
  calc
    _ = ∑ x : ZMod q, χ x * (signedClassMass N q w x : ℂ) := by
      rw [← sum_units_eq_sum_residues χ (fun x => (signedClassMass N q w x : ℂ))]
      exact sum_congr rfl (fun u _ => mul_comm _ _)
    _ = _ := by
      simp_rw [hm, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, Finset.sum_ite_eq, mem_univ,
        ite_true]
      ring

private theorem centered_transform_general (N q : ℕ) [NeZero q] (w : ℕ → ℝ)
    {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    unitCharSum (fun u => (centeredClassMass N q w u : ℂ)) χ =
      unitCharSum (fun u => (signedClassMass N q w u : ℂ)) χ := by
  have hsum : (∑ u : (ZMod q)ˣ, χ (u : ZMod q)) = 0 := by
    simpa using (sum_units_eq_sum_residues χ (fun _ => 1)).trans
      (by simpa using (MulChar.sum_eq_zero_of_ne_one hn))
  unfold unitCharSum centeredClassMass
  simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_zero, sub_zero]

private theorem centered_principal_general (N q : ℕ) [NeZero q] (w : ℕ → ℝ) :
    unitCharSum (fun u => (centeredClassMass N q w u : ℂ)) (1 : DirichletCharacter ℂ q) = 0 := by
  have ht : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hr : (∑ u : (ZMod q)ˣ, centeredClassMass N q w u) = 0 := by
    unfold centeredClassMass
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
      signedClassMean, mul_div_cancel₀ _ ht, sub_self]
  unfold unitCharSum
  calc
    _ = ∑ u : (ZMod q)ˣ, (centeredClassMass N q w u : ℂ) := by
      apply sum_congr rfl
      intro u _
      rw [MulChar.one_apply u.isUnit, mul_one]
    _ = _ := by exact_mod_cast hr

/-- Exact Parseval bridge between even nonprincipal character dispersion of any
real gap-weight sequence w and GapResidueKernel's signedClassVariance. -/
theorem general_char_variance_identity (N q : ℕ) (hq : q.Prime) (w : ℕ → ℝ) :
    (∑ χ ∈ evenNonprincipal q, ‖2 * charSum (fun h => (w h : ℂ)) 1 N q χ⁻¹‖ ^ 2) =
      (q.totient : ℝ) * signedClassVariance N q w := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let f := fun u : (ZMod q)ˣ => (centeredClassMass N q w u : ℂ)
  have hnon (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
      unitCharSum f χ = ∑ h ∈ Ico 1 (1 + N), (w h : ℂ) * (χ (h : ZMod q) + χ (-(h : ZMod q))) :=
    (centered_transform_general N q w hn).trans (mass_transform_general N q w χ)
  have htotal := charParseval_normSq (n := q) f
  have hvanish (χ : DirichletCharacter ℂ q) (ho : χ.Odd) : ‖unitCharSum f χ‖ ^ 2 = 0 := by
    have hn : χ ≠ 1 := by
      rintro rfl
      exact DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ q)
        ⟨DirichletCharacter.even_one, ho⟩
    rw [hnon χ hn]
    simp [ho.eval_neg]
  rw [split_char_sum q (fun χ => ‖unitCharSum f χ‖ ^ 2) hvanish,
    show unitCharSum f 1 = 0 from centered_principal_general N q w] at htotal
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at htotal
  calc
    _ = ∑ χ ∈ evenNonprincipal q, ‖unitCharSum f χ‖ ^ 2 := by
      apply sum_congr rfl
      intro χ hχ
      obtain ⟨he, hn⟩ := mem_evenNonprincipal.mp hχ
      have heq : unitCharSum f χ = 2 * charSum (fun h => (w h : ℂ)) 1 N q χ := by
        rw [hnon χ hn, charSum, mul_sum]
        apply sum_congr rfl
        intro h _
        rw [he.eval_neg]
        ring
      rw [heq, norm_mul, norm_mul, real_char_norm_inv]
    _ = _ := htotal.trans (by
      congr 1
      apply sum_congr rfl
      intro u _
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private theorem short_even_dispersion (N H : ℕ) (hN : 2 ≤ N)
    (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
      ‖2 * charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2) ≤
      (4 * (Real.pi + 1)) * (N : ℝ) ^ (10 / 3 : ℝ) * Real.log N ^ 4 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos : (0 : ℝ) < N := zero_lt_one.trans_le hx
  have hHN : H ≤ N := by
    have h := hH.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 3 : ℝ) ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖2 * charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2 =
        4 * ‖charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ‖ ^ 2 := by
    rw [norm_mul, real_char_norm_inv]
    norm_num
    ring
  have hset : (Ico 1 (1 + N)).filter (fun h => h ≤ H) = Ico 1 (1 + H) := by
    ext h
    simp only [mem_filter, mem_Ico]
    omega
  have hcoeff :
      (∑ h ∈ Ico 1 (1 + N), ‖(shortEvenWeight N H h : ℂ)‖ ^ 2) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2 := by
    calc
      _ = ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => h ≤ H), ‖(shortEvenWeight N H h : ℂ)‖ ^ 2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro h _
        by_cases hh : h ≤ H <;> simp [shortEvenWeight, hh]
      _ ≤ ∑ _h ∈ Ico 1 (1 + H), ((N : ℝ) * Real.log N ^ 2) ^ 2 := by
        rw [hset]
        apply sum_le_sum
        intro h _
        by_cases hcond : Nat.mod h 2 = 0 ∧ h ≤ H
        · rw [shortEvenWeight, ite_eq_left hcond]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (gapWeight_span N h hN).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N h) (sq_nonneg _))
        · simp [shortEvenWeight, hcond]
          exact sq_nonneg _
      _ = (H : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
  have hscale : (N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (10 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hxpos]
    norm_num
  calc
    _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ‖ ^ 2 := by
      simp_rw [hfactor, mul_sum]
    _ ≤ 4 * (((Real.pi + 1) * N) *
        ∑ h ∈ Ico 1 (1 + N), ‖(shortEvenWeight N H h : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (band_char_sieve N N le_rfl _) (by norm_num)
    _ ≤ 4 * (((Real.pi + 1) * N) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2)) := by
      gcongr
    _ = (4 * (Real.pi + 1)) * ((N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.log N ^ 4 := by ring
    _ = _ := by rw [hscale]

private theorem terminal_even_dispersion (N H L : ℕ) (hN : 2 ≤ N) (hL : L ≤ N)
    (hLpow : (L : ℝ) ≤ (N : ℝ) ^ (7 / 9 : ℝ)) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
      ‖2 * charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) ≤
      (4 * (Real.pi + 1)) * (N : ℝ) ^ (10 / 3 : ℝ) * Real.log N ^ 4 := by
  have hxpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖2 * charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2 =
        4 * ‖charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ‖ ^ 2 := by
    rw [norm_mul, real_char_norm_inv]
    norm_num
    ring
  have hsub : (Ico 1 (1 + N)).filter (fun h => N < h + L) ⊆ Ico (1 + (N - L)) (1 + N) := by
    intro h hh
    obtain ⟨hi, hlt⟩ := mem_filter.mp hh
    obtain ⟨h1, h2⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega, h2⟩
  have hcoeff :
      (∑ h ∈ Ico 1 (1 + N), ‖(terminalEvenWeight N H L h : ℂ)‖ ^ 2) ≤
        ((L : ℝ) ^ 3) * Real.log N ^ 4 := by
    calc
      _ = ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => N < h + L),
          ‖(terminalEvenWeight N H L h : ℂ)‖ ^ 2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro h _
        by_cases hh : N < h + L <;> simp [terminalEvenWeight, hh]
      _ ≤ ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => N < h + L), ((L : ℝ) * Real.log N ^ 2) ^ 2 := by
        apply sum_le_sum
        intro h hh
        have hlt : N < h + L := (mem_filter.mp hh).2
        by_cases hcond : Nat.mod h 2 = 0 ∧ H < h ∧ N < h + L
        · rw [terminalEvenWeight, ite_eq_left hcond]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (gapWeight_span N h hN).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (show N - h ≤ L by omega)) (sq_nonneg _))
        · simp [terminalEvenWeight, hcond]
          exact sq_nonneg _
      _ ≤ ∑ _h ∈ Ico (1 + (N - L)) (1 + N), ((L : ℝ) * Real.log N ^ 2) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = (((1 + N) - (1 + (N - L)) : ℕ) : ℝ) * ((L : ℝ) * Real.log N ^ 2) ^ 2 := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ = (L : ℝ) * ((L : ℝ) * Real.log N ^ 2) ^ 2 := by
        have hnat : (1 + N) - (1 + (N - L)) = L := by omega
        rw [hnat]
      _ = _ := by ring
  have hscale : (N : ℝ) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3 = (N : ℝ) ^ (10 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
    norm_num
  calc
    _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ‖ ^ 2 := by
      simp_rw [hfactor, mul_sum]
    _ ≤ 4 * (((Real.pi + 1) * N) *
        ∑ h ∈ Ico 1 (1 + N), ‖(terminalEvenWeight N H L h : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (band_char_sieve N N le_rfl _) (by norm_num)
    _ ≤ 4 * (((Real.pi + 1) * N) * ((L : ℝ) ^ 3 * Real.log N ^ 4)) := by gcongr
    _ ≤ 4 * (((Real.pi + 1) * N) * (((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3 * Real.log N ^ 4)) := by gcongr
    _ = (4 * (Real.pi + 1)) * ((N : ℝ) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3) * Real.log N ^ 4 := by ring
    _ = _ := by rw [hscale]

/-- Complete explicit reduction of prime dispersion to GapResidueKernel's
signedClassVariance on purely even middle-window gaps H < h <= N - L. -/
theorem dispersion_le_even_mid_variance (N H L : ℕ) (hN : 2 ≤ N)
    (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) (hL : L ≤ N)
    (hLpow : (L : ℝ) ≤ (N : ℝ) ^ (7 / 9 : ℝ)) :
    dispersion N ≤
      16 * (Real.pi + 1) * (Real.log 2) ^ 2 * (N : ℝ) ^ 2 * (Real.log N) ^ 2 +
      32 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ) * (Real.log N) ^ 4 +
      4 * ∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidWeight N H L) := by
  classical
  have hsplit_w (h : ℕ) :
      (gapWeight N h : ℂ) =
        (oddGapWeight N h : ℂ) + (shortEvenWeight N H h : ℂ) +
        (terminalEvenWeight N H L h : ℂ) + (evenMidWeight N H L h : ℂ) := by
    have hr : gapWeight N h =
        oddGapWeight N h + shortEvenWeight N H h +
        terminalEvenWeight N H L h + evenMidWeight N H L h := by
      unfold oddGapWeight shortEvenWeight terminalEvenWeight evenMidWeight
      have hlt2 := nat_mod_two_lt h
      by_cases hmod : Nat.mod h 2 = 0
      · by_cases hh : h ≤ H
        · have hgt : ¬ H < h := by omega
          simp [hmod, hh, hgt]
        · have hgt : H < h := by omega
          by_cases hl : h + L ≤ N
          · have hng : ¬ N < h + L := by omega
            simp [hmod, hh, hgt, hl, hng]
          · have hg : N < h + L := by omega
            simp [hmod, hh, hgt, hl, hg]
      · have h1 : Nat.mod h 2 = 1 := by omega
        simp [h1]
    exact_mod_cast hr
  have h4sq (z₁ z₂ z₃ z₄ : ℂ) :
      ‖z₁ + z₂ + z₃ + z₄‖ ^ 2 ≤ 4 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2) := by
    have htri : ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := by
      calc
        ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁ + z₂ + z₃‖ + ‖z₄‖ := norm_add_le _ _
        _ ≤ (‖z₁ + z₂‖ + ‖z₃‖) + ‖z₄‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖z₁‖ + ‖z₂‖) + ‖z₃‖) + ‖z₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hpow,
      sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
      sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₄‖)]
  have hdisp :
      dispersion N ≤
        4 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2) +
        4 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2) +
        4 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) +
        4 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (evenMidWeight N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) := by
    unfold dispersion
    simp_rw [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have hp := (mem_filter.mp hq).2.1
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro χ hχ
    have hinv : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
    have hsum_eq :
        primeDifferences N q χ⁻¹ =
          2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹ +
          2 * charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ⁻¹ +
          2 * charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ⁻¹ +
          2 * charSum (fun h => (evenMidWeight N H L h : ℂ)) 1 N q χ⁻¹ := by
      rw [primeDifferences_eq_two_charSum_gapWeight N q hp hinv]
      unfold charSum
      simp_rw [hsplit_w, add_mul, sum_add_distrib]
      ring
    rw [hsum_eq]
    linarith only [h4sq
      (2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹)
      (2 * charSum (fun h => (shortEvenWeight N H h : ℂ)) 1 N q χ⁻¹)
      (2 * charSum (fun h => (terminalEvenWeight N H L h : ℂ)) 1 N q χ⁻¹)
      (2 * charSum (fun h => (evenMidWeight N H L h : ℂ)) 1 N q χ⁻¹)]
  have hmid :
      (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖2 * charSum (fun h => (evenMidWeight N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) =
        ∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidWeight N H L) :=
    sum_congr rfl (fun q hq =>
      general_char_variance_identity N q (mem_filter.mp hq).2.1 (evenMidWeight N H L))
  rw [hmid] at hdisp
  linarith only [hdisp, odd_gap_dispersion_bound N hN, short_even_dispersion N H hN hH,
    terminal_even_dispersion N H L hN hL hLpow]

/-! ### Pillar 4: GapResidueKernel wiring, even-ramp subtraction, and collision vanishing -/

private theorem signedClassMass_sub (N q : ℕ) (a b : ℕ → ℝ) (x : ZMod q) :
    signedClassMass N q (fun h => a h - b h) x =
      signedClassMass N q a x - signedClassMass N q b x := by
  classical
  unfold signedClassMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  split_ifs <;> ring

private theorem centeredClassMass_sub (N q : ℕ) (a b : ℕ → ℝ) (u : (ZMod q)ˣ) :
    centeredClassMass N q (fun h => a h - b h) u =
      centeredClassMass N q a u - centeredClassMass N q b u := by
  unfold centeredClassMass signedClassMean
  simp_rw [signedClassMass_sub, sum_sub_distrib, sub_div]
  ring

theorem signedClassVariance_le_residual (N q : ℕ) (actual model : ℕ → ℝ) :
    signedClassVariance N q actual ≤
      2 * signedClassVariance N q model +
      2 * signedClassVariance N q (fun h => actual h - model h) := by
  simp only [signedClassVariance, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [centeredClassMass_sub]
  nlinarith only [sq_nonneg (centeredClassMass N q actual u - 2 * centeredClassMass N q model u)]

private noncomputable def signedGapIndicator (q h : ℕ) (u : (ZMod q)ˣ) : ℝ := by
  classical
  exact (if (h : ZMod q) = (u : ZMod q) then 1 else 0) +
    (if -(h : ZMod q) = (u : ZMod q) then 1 else 0)

private noncomputable def gapMultiplicity (q h : ℕ) : ℝ := by
  classical
  exact if IsUnit (h : ZMod q) then 2 else 0

private noncomputable def gapCollision (q h k : ℕ) : ℝ := by
  classical
  exact if IsUnit (h : ZMod q) then
    (if (h : ZMod q) = (k : ZMod q) then 2 else 0) +
    (if (h : ZMod q) = -(k : ZMod q) then 2 else 0)
    else 0

private theorem sum_unit_delta (q : ℕ) (a : ZMod q) :
    (∑ u : (ZMod q)ˣ, (if a = (u : ZMod q) then (1 : ℝ) else 0)) =
      if IsUnit a then 1 else 0 := by
  classical
  by_cases ha : IsUnit a
  · let x := ha.unit
    rw [ite_eq_left ha]
    have he (u : (ZMod q)ˣ) : a = (u : ZMod q) ↔ x = u := by
      rw [← ha.unit_spec]
      exact Units.val_injective.eq_iff
    simp [he]
  · rw [ite_eq_right ha]
    apply sum_eq_zero
    intro u _
    have hn : a ≠ (u : ZMod q) := fun he => ha (he ▸ u.isUnit)
    simp [hn]

private theorem sum_unit_delta_mul (q : ℕ) (a b : ZMod q) :
    (∑ u : (ZMod q)ˣ, ((if a = (u : ZMod q) then (1 : ℝ) else 0) *
      (if b = (u : ZMod q) then (1 : ℝ) else 0))) =
      if a = b then (if IsUnit a then 1 else 0) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ← sum_unit_delta q a]
    apply sum_congr rfl
    intro u _
    split_ifs <;> norm_num
  · rw [ite_eq_right hab]
    apply sum_eq_zero
    intro u _
    by_cases ha : a = (u : ZMod q)
    · have hb : b ≠ (u : ZMod q) := fun h => hab (ha.trans h.symm)
      simp [ha, hb]
    · simp [ha]

private theorem sum_signedGapIndicator (q h : ℕ) :
    (∑ u : (ZMod q)ˣ, signedGapIndicator q h u) = gapMultiplicity q h := by
  classical
  unfold signedGapIndicator gapMultiplicity
  rw [sum_add_distrib, sum_unit_delta, sum_unit_delta]
  simp only [IsUnit.neg_iff]
  split_ifs <;> norm_num

private theorem sum_signedGapIndicator_mul (q h k : ℕ) :
    (∑ u : (ZMod q)ˣ, signedGapIndicator q h u * signedGapIndicator q k u) =
      gapCollision q h k := by
  classical
  unfold signedGapIndicator gapCollision
  simp_rw [add_mul, mul_add, sum_add_distrib, sum_unit_delta_mul, IsUnit.neg_iff, neg_inj,
    neg_eq_iff_eq_neg]
  by_cases hh : IsUnit (h : ZMod q)
  · simp only [hh, ite_true]
    split_ifs <;> norm_num
  · simp only [hh, ite_false]
    split_ifs <;> norm_num

private theorem sum_centered_product (q : ℕ) [NeZero q] (a b : (ZMod q)ˣ → ℝ) :
    (∑ u : (ZMod q)ˣ,
      (a u - (∑ v : (ZMod q)ˣ, a v) / q.totient) *
      (b u - (∑ v : (ZMod q)ˣ, b v) / q.totient)) =
      (∑ u : (ZMod q)ˣ, a u * b u) -
        (∑ u : (ZMod q)ˣ, a u) * (∑ v : (ZMod q)ˣ, b v) / q.totient := by
  let A := ∑ u : (ZMod q)ˣ, a u
  let B := ∑ u : (ZMod q)ˣ, b u
  have hq : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  change (∑ u : (ZMod q)ˣ, (a u - A / q.totient) * (b u - B / q.totient)) = _
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  change (∑ u : (ZMod q)ˣ, a u * b u) - A / q.totient * B -
    (A * (B / q.totient) - (q.totient : ℝ) * (A / q.totient) * (B / q.totient)) =
    (∑ u : (ZMod q)ˣ, a u * b u) - A * B / q.totient
  field_simp
  ring

private theorem centered_mass_eq_sum (N q : ℕ) (w : ℕ → ℝ) (u : (ZMod q)ˣ) :
    centeredClassMass N q w u =
      ∑ h ∈ Ico 1 (1 + N), w h * (signedGapIndicator q h u - gapMultiplicity q h / q.totient) := by
  classical
  have hm (x : (ZMod q)ˣ) :
      signedClassMass N q w x = ∑ h ∈ Ico 1 (1 + N), w h * signedGapIndicator q h x := by
    unfold signedClassMass signedGapIndicator
    apply sum_congr rfl
    intro h _
    split_ifs <;> ring
  rw [centeredClassMass, hm, signedClassMean]
  simp_rw [hm]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_signedGapIndicator, mul_sub, sum_sub_distrib, sum_div]
  congr 1
  apply sum_congr rfl
  intro h _
  ring

theorem signed_class_variance_smul (N q : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    signedClassVariance N q (fun h => c * w h) = c ^ 2 * signedClassVariance N q w := by
  have he (u : (ZMod q)ˣ) :
      centeredClassMass N q (fun h => c * w h) u = c * centeredClassMass N q w u := by
    rw [centered_mass_eq_sum, centered_mass_eq_sum, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  simp only [signedClassVariance, he, mul_pow, mul_sum]

theorem normalized_gap_zero_total (N : ℕ) (actual model : ℕ → ℝ)
    (hm : (∑ h ∈ Ico 1 (1 + N), model h) ≠ 0) :
    (∑ h ∈ Ico 1 (1 + N), normalizedGapResidual N actual model h) = 0 := by
  unfold normalizedGapResidual gapMassScale
  rw [sum_sub_distrib, ← mul_sum, div_mul_cancel₀ _ hm, sub_self]

theorem signed_variance_exact_cross (N q : ℕ) (hp : q.Prime) (hq : 2 < q) (w : ℕ → ℝ) :
    signedClassVariance N q w =
      2 * gapUnitSquareMass N q w + gapCongruenceCross N q 1 w +
        gapCongruenceCross N q (-1) w -
        4 * (∑ h ∈ (Ico 1 (1 + N)).filter (fun h : ℕ => IsUnit (h : ZMod q)), w h) ^ 2 /
          q.totient := by
  classical
  have : NeZero q := ⟨hp.ne_zero⟩
  have : Fact q.Prime := ⟨hp⟩
  let S := Ico 1 (1 + N)
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    simp only [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num,
      ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hh
    omega
  have hd (h : ℕ) : gapCollision q h h = if IsUnit (h : ZMod q) then 2 else 0 := by
    by_cases hu : IsUnit (h : ZMod q)
    · have ha : (h : ZMod q) ≠ -(h : ZMod q) := by
        intro he
        have hm : (2 : ZMod q) * (h : ZMod q) = 0 := by
          rw [two_mul]
          calc
            _ = (h : ZMod q) + (-(h : ZMod q)) := congrArg ((h : ZMod q) + ·) he
            _ = _ := add_neg_cancel _
        exact (mul_eq_zero.mp hm).elim h2 hu.ne_zero
      simp only [gapCollision, hu, ite_true, ha, ite_false, add_zero]
    · simp only [gapCollision, hu, ite_false]
  have hker :
      signedClassVariance N q w =
        (∑ h ∈ S, ∑ k ∈ S, w h * w k * gapCollision q h k) -
          (∑ h ∈ S, w h * gapMultiplicity q h) ^ 2 / q.totient := by
    have hstep :
        signedClassVariance N q w =
          ∑ h ∈ S, ∑ k ∈ S, w h * w k *
            (gapCollision q h k - gapMultiplicity q h * gapMultiplicity q k / q.totient) := by
      unfold signedClassVariance
      simp_rw [centered_mass_eq_sum, sq, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      calc
        _ = ∑ u : (ZMod q)ˣ, (w h * w k) *
            ((signedGapIndicator q h u - gapMultiplicity q h / q.totient) *
              (signedGapIndicator q k u - gapMultiplicity q k / q.totient)) :=
          sum_congr rfl (fun u _ => by ring)
        _ = _ := by
          rw [← mul_sum]
          congr 1
          simpa only [sum_signedGapIndicator, sum_signedGapIndicator_mul] using
            sum_centered_product q (signedGapIndicator q h) (signedGapIndicator q k)
    rw [hstep]
    have hterm (h k : ℕ) :
        w h * w k * (gapCollision q h k - gapMultiplicity q h * gapMultiplicity q k / q.totient) =
          w h * w k * gapCollision q h k -
          ((w h * gapMultiplicity q h) * (w k * gapMultiplicity q k)) / q.totient := by ring
    have hrank :
        (∑ h ∈ S, ∑ k ∈ S, ((w h * gapMultiplicity q h) * (w k * gapMultiplicity q k)) / q.totient) =
          (∑ h ∈ S, w h * gapMultiplicity q h) ^ 2 / q.totient := by
      rw [sq, sum_mul_sum]
      simp_rw [sum_div]
    simp_rw [hterm, sum_sub_distrib]
    rw [hrank]
  have hmul :
      (∑ h ∈ S, w h * gapMultiplicity q h) =
        2 * ∑ h ∈ S.filter (fun h : ℕ => IsUnit (h : ZMod q)), w h := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro h _
    by_cases hh : IsUnit (h : ZMod q)
    · simp only [gapMultiplicity, hh, ite_true, mul_comm]
    · simp only [gapMultiplicity, hh, ite_false, mul_zero]
  have hsplit :
      (∑ h ∈ S, ∑ k ∈ S, w h * w k * gapCollision q h k) =
        (∑ h ∈ S, w h * w h * gapCollision q h h) +
          ∑ h ∈ S, ∑ k ∈ S.erase h, w h * w k * gapCollision q h k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro h hh
    simpa only [add_comm] using
      (sum_erase_add S (fun k => w h * w k * gapCollision q h k) hh).symm
  have hmain : (∑ h ∈ S, w h * w h * gapCollision q h h) = 2 * gapUnitSquareMass N q w := by
    unfold gapUnitSquareMass
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro h _
    rw [hd]
    split_ifs <;> ring
  have ht (h k : ℕ) : w h * w k * gapCollision q h k =
      (if IsUnit (h : ZMod q) ∧ (h : ZMod q) = (1 : ZMod q) * (k : ZMod q)
        then 2 * w h * w k else 0) +
      (if IsUnit (h : ZMod q) ∧ (h : ZMod q) = (-1 : ZMod q) * (k : ZMod q)
        then 2 * w h * w k else 0) := by
    unfold gapCollision
    simp only [one_mul, neg_mul]
    by_cases hu : IsUnit (h : ZMod q)
    · simp only [hu, ite_true, true_and]
      split_ifs <;> ring
    · simp only [hu, ite_false, false_and, mul_zero, add_zero]
  rw [hker, hsplit, hmain, hmul]
  simp_rw [ht, sum_add_distrib]
  unfold gapCongruenceCross
  ring

theorem signed_variance_cross_upper (N q : ℕ) (hp : q.Prime) (hq : 2 < q) (w : ℕ → ℝ) :
    signedClassVariance N q w ≤
      2 * gapUnitSquareMass N q w + gapCongruenceCross N q 1 w + gapCongruenceCross N q (-1) w := by
  rw [signed_variance_exact_cross N q hp hq w]
  exact sub_le_self _ (by positivity)

private theorem sum_mod_period (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (hf : ∑ x, f x = 0) (N : ℕ) :
    (∑ m ∈ range N, f (m : ZMod q)) = ∑ m ∈ range (Nat.mod N q), f (m : ZMod q) := by
  have hq : (∑ m ∈ range q, f (m : ZMod q)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Eq.trans _ hf
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro m
    congr 1
    cases q with
    | zero => exact Fin.elim0 m
    | succ k => exact Fin.cast_val_eq_self m
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · have hm : Nat.mod N q = N := Nat.mod_eq_of_lt hN
      rw [hm]
    · have hle : q ≤ N := by omega
      have hk : N - q < N := by have := NeZero.pos q; omega
      calc
        _ = (∑ m ∈ range q, f (m : ZMod q)) +
            ∑ m ∈ range (N - q), f ((q + m : ℕ) : ZMod q) := by
          conv_lhs => rw [show N = q + (N - q) by omega]
          rw [sum_range_add]
        _ = ∑ m ∈ range (N - q), f (m : ZMod q) := by simp [hq]
        _ = _ := by
          have hm : Nat.mod (N - q) q = Nat.mod N q := (Nat.mod_eq_sub_mod hle).symm
          rw [ih (N - q) hk, hm]

private theorem interval_model_bound (M d q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) :
    ‖intervalModel M d q χ‖ ≤ (q : ℝ) ^ 2 := by
  let K := Nat.mod M q
  have hsum : (∑ x, χ x) = 0 := MulChar.sum_eq_zero_of_ne_one hn
  have hright (b : ZMod q) : (∑ x, χ (x - b)) = 0 :=
    (Fintype.sum_equiv (Equiv.subRight b) _ _ (fun _ => rfl)).trans hsum
  have hleft (b : ZMod q) : (∑ x, χ (b - x)) = 0 :=
    (Fintype.sum_equiv (Equiv.subLeft b) _ _ (fun _ => rfl)).trans hsum
  have hred : intervalModel M d q χ =
      χ (d : ZMod q) * ∑ r ∈ range K, ∑ p ∈ range K, χ ((p : ZMod q) - (r : ZMod q)) := by
    unfold intervalModel
    simp_rw [map_mul, ← mul_sum]
    congr 1
    calc
      _ = ∑ r ∈ range M, ∑ p ∈ range K, χ ((p : ZMod q) - (r : ZMod q)) :=
        sum_congr rfl (fun r _ => sum_mod_period q (fun x => χ (x - (r : ZMod q))) (hright _) M)
      _ = ∑ p ∈ range K, ∑ r ∈ range K, χ ((p : ZMod q) - (r : ZMod q)) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl (fun p _ => sum_mod_period q (fun x => χ ((p : ZMod q) - x)) (hleft _) M)
      _ = _ := Finset.sum_comm
  rw [hred, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  calc
    _ ≤ ∑ r ∈ range K, ‖∑ p ∈ range K, χ ((p : ZMod q) - (r : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range K, ∑ _p ∈ range K, (1 : ℝ) := by
      apply sum_le_sum
      intro r _
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p _ => χ.norm_le_one _))
    _ = (K : ℝ) ^ 2 := by simp [sq]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_left (Nat.mod_lt M (NeZero.pos q)).le 2

private theorem interval_model_dispersion (N M d : ℕ) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖intervalModel M d q χ⁻¹‖ ^ 2) ≤ (N : ℝ) ^ 3 := by
  classical
  have hs : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hc : (band N).card ≤ N.sqrt := by
    have h := card_filter_le (Icc 2 N.sqrt) (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
    rw [Nat.card_Icc] at h
    exact h.trans (by omega)
  calc
    _ ≤ ∑ _q ∈ band N, (N.sqrt : ℝ) * (N : ℝ) ^ 2 := by
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      have : NeZero q := ⟨hp.ne_zero⟩
      have hqN := (mem_Icc.mp (mem_filter.mp hq).1).2
      have hcard : (evenNonprincipal q).card ≤ N.sqrt := by
        calc
          _ ≤ Fintype.card (DirichletCharacter ℂ q) := card_le_univ _
          _ = q.totient := by
            rw [← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          _ ≤ _ := (Nat.totient_le q).trans hqN
      calc
        _ ≤ ∑ _χ ∈ evenNonprincipal q, (N : ℝ) ^ 2 := by
          apply sum_le_sum
          intro χ hχ
          have hn : χ⁻¹ ≠ 1 := by simpa using (mem_evenNonprincipal.mp hχ).2
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (interval_model_bound M d q hn).trans
            ((pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast hqN) 2).trans hs)
        _ = ((evenNonprincipal q).card : ℝ) * (N : ℝ) ^ 2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = ((band N).card : ℝ) * ((N.sqrt : ℝ) * (N : ℝ) ^ 2) := by simp
    _ ≤ (N.sqrt : ℝ) * ((N.sqrt : ℝ) * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (N.sqrt : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

/-- Exact algebraic identification of intervalModel with the even triangular
ramp character sum for any even Dirichlet character at a prime modulus. -/
theorem intervalModel_two_eq_evenRamp (N M q : ℕ) (hM : 2 * M ≤ N) (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (he : χ.Even) :
    intervalModel M 2 q χ = 2 * charSum (fun h => (evenRamp M h : ℂ)) 1 N q χ := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let T := fun r p : ℕ => χ ((2 : ZMod q) * ((p : ZMod q) - (r : ZMod q)))
  have hswap (r p : ℕ) : T p r = T r p := by
    dsimp only [T]
    have hneg : (2 : ZMod q) * ((r : ZMod q) - (p : ZMod q)) =
        -((2 : ZMod q) * ((p : ZMod q) - (r : ZMod q))) := by ring
    rw [hneg, he.eval_neg]
  have hpair (r p : ℕ) :
      T r p = (if r < p then T r p else 0) + (if p < r then T p r else 0) := by
    rcases lt_trichotomy r p with hl | rfl | hl
    · simp [hl, hl.not_gt]
    · simp [T, MulChar.map_nonunit χ (not_isUnit_zero : ¬IsUnit (0 : ZMod q))]
    · simp [hl, hl.not_gt, hswap p r]
  have hcomm :
      (∑ r ∈ range M, ∑ p ∈ range M, if p < r then T p r else 0) =
        ∑ r ∈ range M, ∑ p ∈ range M, if r < p then T r p else 0 := Finset.sum_comm
  have hstep1 :
      intervalModel M 2 q χ = 2 * ∑ r ∈ range M, ∑ p ∈ range M, if r < p then T r p else 0 := by
    unfold intervalModel
    change (∑ r ∈ range M, ∑ p ∈ range M, T r p) = _
    calc
      _ = ∑ r ∈ range M, ∑ p ∈ range M,
          ((if r < p then T r p else 0) + (if p < r then T p r else 0)) :=
        sum_congr rfl (fun r _ => sum_congr rfl (fun p _ => hpair r p))
      _ = _ := by
        simp_rw [sum_add_distrib]
        rw [hcomm, ← two_mul]
  have hstep2 :
      (∑ r ∈ range M, ∑ p ∈ range M, if r < p then T r p else 0) =
        ∑ k ∈ Ico 1 M, ((M - k : ℕ) : ℂ) * χ ((2 * k : ℕ) : ZMod q) := by
    calc
      _ = ∑ r ∈ range M, ∑ k ∈ Ico 1 M,
          if r + k < M then χ ((2 * k : ℕ) : ZMod q) else 0 := by
        apply sum_congr rfl
        intro r hr
        have hrM := mem_range.mp hr
        rw [← sum_filter, ← sum_filter]
        refine sum_bij (fun p _ => p - r) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpM, hrp⟩ := mem_filter.mp hp
          have hpM' := mem_range.mp hpM
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (mem_filter.mp hp₁).2
          have h2 := (mem_filter.mp hp₂).2
          omega
        · intro k hk
          obtain ⟨hkI, hlt⟩ := mem_filter.mp hk
          obtain ⟨hk1, _⟩ := mem_Ico.mp hkI
          exact ⟨r + k, mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩, by omega⟩
        · intro p hp
          have hrp : r < p := (mem_filter.mp hp).2
          dsimp only [T]
          congr 1
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrp.le]
      _ = ∑ k ∈ Ico 1 M, ∑ r ∈ range M, if r + k < M then χ ((2 * k : ℕ) : ZMod q) else 0 :=
        Finset.sum_comm
      _ = ∑ k ∈ Ico 1 M, ((M - k : ℕ) : ℂ) * χ ((2 * k : ℕ) : ZMod q) := by
        apply sum_congr rfl
        intro k hk
        have hkM := (mem_Ico.mp hk).2
        have hfilt : (range M).filter (fun r => r + k < M) = range (M - k) := by
          ext r
          simp only [mem_filter, mem_range]
          omega
        rw [← sum_filter, hfilt, sum_const, card_range, nsmul_eq_mul]
  have hstep3 :
      (∑ k ∈ Ico 1 M, ((M - k : ℕ) : ℂ) * χ ((2 * k : ℕ) : ZMod q)) =
        charSum (fun h => (evenRamp M h : ℂ)) 1 N q χ := by
    unfold charSum
    have hfilt :
        (∑ h ∈ Ico 1 (1 + N), (evenRamp M h : ℂ) * χ (h : ZMod q)) =
          ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => Nat.mod h 2 = 0 ∧ h < 2 * M),
            ((M - h / 2 : ℕ) : ℂ) * χ (h : ZMod q) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases hc : Nat.mod h 2 = 0 ∧ h < 2 * M
      · simp [evenRamp, hc]
      · simp [evenRamp, hc]
    rw [hfilt]
    refine sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkM⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, nat_mod_two_mul k, by omega⟩
    · intro k₁ _ k₂ _ heq
      omega
    · intro h hh
      obtain ⟨hI, hmod, hlt⟩ := mem_filter.mp hh
      obtain ⟨h1, _⟩ := mem_Ico.mp hI
      have h2 := (nat_mod_two_eq_zero_iff h).mp hmod
      exact ⟨h / 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      have hdiv : (2 * k) / 2 = k := by omega
      rw [hdiv]
  rw [hstep1, hstep2, hstep3]

/-- The deterministic even triangular ramp model has weighted band variance at
most N^3, beating the N^(10/3) target by N^(1/3). -/
theorem evenRamp_variance_band_bound (N : ℕ) :
    (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2))) ≤
      (N : ℝ) ^ 3 := by
  have heq :
      (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2))) =
        ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖intervalModel (N / 2) 2 q χ⁻¹‖ ^ 2 := by
    apply sum_congr rfl
    intro q hq
    have hp := (mem_filter.mp hq).2.1
    rw [← general_char_variance_identity N q hp (evenRamp (N / 2))]
    apply sum_congr rfl
    intro χ hχ
    have hinv : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
    rw [intervalModel_two_eq_evenRamp N (N / 2) q (by omega) hp hinv]
  rw [heq]
  exact interval_model_dispersion N (N / 2) 2

/-- Lower bound on the total mass of the even triangular ramp model. -/
theorem evenRamp_total_mass_lower (N : ℕ) (hN : 8 ≤ N) :
    (N : ℝ) ^ 2 / 16 ≤ ∑ h ∈ Ico 1 (1 + N), evenRamp (N / 2) h := by
  let M := N / 2
  have hsum :
      (∑ h ∈ Ico 1 (1 + N), evenRamp M h) = ∑ k ∈ Ico 1 M, ((M - k : ℕ) : ℝ) := by
    have hfilt :
        (∑ h ∈ Ico 1 (1 + N), evenRamp M h) =
          ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => Nat.mod h 2 = 0 ∧ h < 2 * M),
            ((M - h / 2 : ℕ) : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases hc : Nat.mod h 2 = 0 ∧ h < 2 * M
      · simp [evenRamp, hc]
      · simp [evenRamp, hc]
    rw [hfilt]
    symm
    refine sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkM⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, nat_mod_two_mul k, by omega⟩
    · intro k₁ _ k₂ _ heq
      omega
    · intro h hh
      obtain ⟨hI, hmod, hlt⟩ := mem_filter.mp hh
      obtain ⟨h1, _⟩ := mem_Ico.mp hI
      have h2 := (nat_mod_two_eq_zero_iff h).mp hmod
      exact ⟨h / 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      have hdiv : (2 * k) / 2 = k := by omega
      rw [hdiv]
  have htri_nat : 2 * (∑ k ∈ Ico 1 M, (M - k)) = M * (M - 1) := by
    have hrev : ∑ k ∈ Ico 1 M, (M - k) = ∑ j ∈ Ico 1 M, j := by
      refine sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := mem_Ico.mp hk₁
        have h2 := mem_Ico.mp hk₂
        omega
      · intro j hj
        obtain ⟨h1, h2⟩ := mem_Ico.mp hj
        exact ⟨M - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    have hrange : ∑ j ∈ range M, j = ∑ j ∈ Ico 1 M, j := by
      have hM0 : 0 < M := by omega
      rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ M)]
      simp
    rw [hrev, ← hrange, mul_comm, Finset.sum_range_id_mul_two]
  have htri_real : (2 : ℝ) * (∑ k ∈ Ico 1 M, ((M - k : ℕ) : ℝ)) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast htri_nat
  have hM4 : 4 ≤ M := by omega
  have hNle : N ≤ 2 * M + 1 := by omega
  have hquad : (N : ℝ) ^ 2 ≤ 8 * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
    have hnat : N ^ 2 ≤ 8 * (M * (M - 1)) := by
      have h1 : N ^ 2 ≤ (2 * M + 1) ^ 2 := Nat.pow_le_pow_left hNle 2
      have h2 : (2 * M + 1) ^ 2 ≤ 8 * (M * (M - 1)) := by
        obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        have hm3 : 3 ≤ m := by omega
        rw [hm]
        simp only [Nat.add_sub_cancel]
        nlinarith
      exact h1.trans h2
    exact_mod_cast hnat
  rw [hsum]
  linarith only [htri_real, hquad]

/-- Upper bound on the total mass of even prime gaps via Chebyshev's bound. -/
theorem evenGapWeight_total_mass_le (N : ℕ) :
    (∑ h ∈ Ico 1 (1 + N), evenGapWeight N h) ≤ ((Real.log 4 + 4) * (N : ℝ)) ^ 2 := by
  classical
  let P := primesBelow N
  have hle_gap :
      (∑ h ∈ Ico 1 (1 + N), evenGapWeight N h) ≤ ∑ h ∈ Ico 1 (1 + N), gapWeight N h := by
    apply sum_le_sum
    intro h _
    unfold evenGapWeight
    split_ifs
    · exact le_rfl
    · exact gapWeight_nonneg N h
  have hgap_pairs :
      (∑ h ∈ Ico 1 (1 + N), gapWeight N h) =
        ∑ r ∈ P, ∑ p ∈ P, if r < p then Real.log r * Real.log p else 0 := by
    calc
      _ = ∑ h ∈ Ico 1 (1 + N), ∑ r ∈ P,
          if r + h ∈ P then Real.log r * Real.log (r + h : ℕ) else 0 := by
        apply sum_congr rfl
        intro h _
        rw [gapWeight, sum_filter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter, ← sum_filter]
        refine sum_bij (fun h _ => r + h) ?_ ?_ ?_ ?_
        · intro h hh
          obtain ⟨hi, hp⟩ := mem_filter.mp hh
          obtain ⟨hl, _⟩ := mem_Ico.mp hi
          exact mem_filter.mpr ⟨hp, by omega⟩
        · intro h _ k _ hk
          exact Nat.add_left_cancel hk
        · intro p hp
          obtain ⟨hm, hl⟩ := mem_filter.mp hp
          have hpN : p < N := mem_range.mp (mem_filter.mp hm).1
          have heq : r + (p - r) = p := by omega
          have hm' : r + (p - r) ∈ P := by rw [heq]; exact hm
          exact ⟨p - r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hm'⟩, heq⟩
        · intro h _
          rfl
  have hlogP (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have hpairs_le :
      (∑ r ∈ P, ∑ p ∈ P, if r < p then Real.log r * Real.log p else 0) ≤
        (∑ p ∈ P, Real.log p) ^ 2 := by
    rw [sq, sum_mul_sum]
    apply sum_le_sum
    intro r hr
    apply sum_le_sum
    intro p hp
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hlogP r hr) (hlogP p hp)
  have hsumP : (∑ p ∈ P, Real.log p) ≤ (Real.log 4 + 4) * (N : ℝ) := by
    calc
      ∑ p ∈ P, Real.log p = ∑ m ∈ range N, if m.Prime then ArithmeticFunction.vonMangoldt m else 0 := by
        rw [← sum_filter]
        apply sum_congr rfl
        intro p hp
        exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
      _ ≤ ∑ m ∈ range N, ArithmeticFunction.vonMangoldt m := by
        apply sum_le_sum
        intro m _
        by_cases hp : m.Prime
        · simp [hp]
        · simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ _ := Chebyshev.sum_range_vonMangoldt_le N
  have hsumP0 : 0 ≤ ∑ p ∈ P, Real.log p := sum_nonneg hlogP
  calc
    (∑ h ∈ Ico 1 (1 + N), evenGapWeight N h)
      ≤ ∑ h ∈ Ico 1 (1 + N), gapWeight N h := hle_gap
    _ ≤ (∑ p ∈ P, Real.log p) ^ 2 := hgap_pairs ▸ hpairs_le
    _ ≤ _ := pow_le_pow_left₀ hsumP0 hsumP 2

/-- The mass-matching scale between the actual even prime-gap weights and the
deterministic even triangular ramp is uniformly O(1). -/
theorem even_ramp_scale_le (N : ℕ) (hN : 8 ≤ N) :
    0 ≤ gapMassScale N (evenGapWeight N) (evenRamp (N / 2)) ∧
    gapMassScale N (evenGapWeight N) (evenRamp (N / 2)) ≤ 16 * (Real.log 4 + 4) ^ 2 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnum0 : 0 ≤ ∑ h ∈ Ico 1 (1 + N), evenGapWeight N h := by
    apply sum_nonneg
    intro h _
    unfold evenGapWeight
    split_ifs
    · exact gapWeight_nonneg N h
    · exact le_rfl
  have hden_lo := evenRamp_total_mass_lower N hN
  have hden_pos : 0 < ∑ h ∈ Ico 1 (1 + N), evenRamp (N / 2) h :=
    lt_of_lt_of_le (by positivity) hden_lo
  refine ⟨div_nonneg hnum0 hden_pos.le, ?_⟩
  rw [gapMassScale, div_le_iff₀ hden_pos]
  calc
    (∑ h ∈ Ico 1 (1 + N), evenGapWeight N h)
      ≤ ((Real.log 4 + 4) * (N : ℝ)) ^ 2 := evenGapWeight_total_mass_le N
    _ = (16 * (Real.log 4 + 4) ^ 2) * ((N : ℝ) ^ 2 / 16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden_lo (by positivity)

/-- Complete unconditional wiring of prime dispersion to the zero-total,
purely-even normalized gap residual and its signed congruence cross terms. -/
theorem dispersion_le_normalized_even_cross (N : ℕ) (hN : 17 ≤ N) :
    let ρ := normalizedGapResidual N (evenGapWeight N) (evenRamp (N / 2))
    (∑ h ∈ Ico 1 (1 + N), ρ h) = 0 ∧
    (∀ h : ℕ, Nat.mod h 2 ≠ 0 → ρ h = 0) ∧
    dispersion N ≤
      8 * (Real.pi + 1) * (Real.log 2) ^ 2 * (N : ℝ) ^ 2 * (Real.log N) ^ 2 +
      4 * (16 * (Real.log 4 + 4) ^ 2) ^ 2 * (N : ℝ) ^ 3 +
      4 * ∑ q ∈ band N, (q.totient : ℝ) *
        (2 * gapUnitSquareMass N q ρ +
          gapCongruenceCross N q 1 ρ +
          gapCongruenceCross N q (-1) ρ) := by
  classical
  dsimp only
  let ρ := normalizedGapResidual N (evenGapWeight N) (evenRamp (N / 2))
  let c := gapMassScale N (evenGapWeight N) (evenRamp (N / 2))
  have hden_ne : (∑ h ∈ Ico 1 (1 + N), evenRamp (N / 2) h) ≠ 0 :=
    (lt_of_lt_of_le (by
      have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity) (evenRamp_total_mass_lower N (by omega))).ne'
  refine ⟨normalized_gap_zero_total N (evenGapWeight N) (evenRamp (N / 2)) hden_ne, ?_, ?_⟩
  · intro h hodd
    simp [normalizedGapResidual, evenGapWeight, evenRamp, hodd]
  · have hsplit_oe :
        dispersion N ≤
          2 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
            ‖2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2) +
          2 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
            ‖2 * charSum (fun h => (evenGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2) := by
      unfold dispersion
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro χ hχ
      have hinv : χ⁻¹.Even := by
        change χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
      have hgap_oe (h : ℕ) : (gapWeight N h : ℂ) = (oddGapWeight N h : ℂ) + (evenGapWeight N h : ℂ) := by
        have hr : gapWeight N h = oddGapWeight N h + evenGapWeight N h := by
          unfold oddGapWeight evenGapWeight
          have hlt2 := nat_mod_two_lt h
          by_cases hm : Nat.mod h 2 = 0
          · simp [hm]
          · have hm1 : Nat.mod h 2 = 1 := by omega
            simp [hm1]
        exact_mod_cast hr
      have heq :
          primeDifferences N q χ⁻¹ =
            2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹ +
            2 * charSum (fun h => (evenGapWeight N h : ℂ)) 1 N q χ⁻¹ := by
        rw [primeDifferences_eq_two_charSum_gapWeight N q hp hinv]
        unfold charSum
        simp_rw [hgap_oe, add_mul, sum_add_distrib]
        ring
      rw [heq]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith only [sq_nonneg
        (‖2 * charSum (fun h => (oddGapWeight N h : ℂ)) 1 N q χ⁻¹‖ -
          ‖2 * charSum (fun h => (evenGapWeight N h : ℂ)) 1 N q χ⁻¹‖)]
    have heven_var :
        (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (evenGapWeight N h : ℂ)) 1 N q χ⁻¹‖ ^ 2) =
          ∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenGapWeight N) :=
      sum_congr rfl (fun q hq =>
        general_char_variance_identity N q (mem_filter.mp hq).2.1 (evenGapWeight N))
    have hvar_split :
        (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenGapWeight N)) ≤
          2 * c ^ 2 * (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2))) +
          2 * ∑ q ∈ band N, (q.totient : ℝ) *
            (2 * gapUnitSquareMass N q ρ +
              gapCongruenceCross N q 1 ρ +
              gapCongruenceCross N q (-1) ρ) := by
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      have h2q := band_two_lt hN hq
      have hres := signedClassVariance_le_residual N q (evenGapWeight N)
        (fun h => c * evenRamp (N / 2) h)
      rw [signed_class_variance_smul] at hres
      have hcross := signed_variance_cross_upper N q hp h2q ρ
      have hphi0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
      have hcomb :
          signedClassVariance N q (evenGapWeight N) ≤
            2 * (c ^ 2 * signedClassVariance N q (evenRamp (N / 2))) +
            2 * (2 * gapUnitSquareMass N q ρ +
              gapCongruenceCross N q 1 ρ +
              gapCongruenceCross N q (-1) ρ) := by
        change signedClassVariance N q (evenGapWeight N) ≤
          2 * (c ^ 2 * signedClassVariance N q (evenRamp (N / 2))) +
          2 * signedClassVariance N q ρ at hres
        linarith only [hres, hcross]
      calc
        (q.totient : ℝ) * signedClassVariance N q (evenGapWeight N)
          ≤ (q.totient : ℝ) * (2 * (c ^ 2 * signedClassVariance N q (evenRamp (N / 2))) +
              2 * (2 * gapUnitSquareMass N q ρ +
                gapCongruenceCross N q 1 ρ +
                gapCongruenceCross N q (-1) ρ)) :=
          mul_le_mul_of_nonneg_left hcomb hphi0
        _ = _ := by ring
    obtain ⟨hc0, hcle⟩ := even_ramp_scale_le N (by omega)
    have hcsq : c ^ 2 ≤ (16 * (Real.log 4 + 4) ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
    have hmodel_nonneg :
        0 ≤ ∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2)) :=
      sum_nonneg (fun q _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))
    have hmodel_bound :
        c ^ 2 * (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2))) ≤
          (16 * (Real.log 4 + 4) ^ 2) ^ 2 * (N : ℝ) ^ 3 :=
      mul_le_mul hcsq (evenRamp_variance_band_bound N) hmodel_nonneg (sq_nonneg _)
    rw [heven_var] at hsplit_oe
    linarith only [hsplit_oe, odd_gap_dispersion_bound N (by omega), hvar_split, hmodel_bound]

/-- Truncated deterministic even triangular ramp restricted to the middle window
H < h <= N - L. -/
noncomputable def evenMidRamp (N H L h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ H < h ∧ h + L ≤ N then evenRamp (N / 2) h else 0

private noncomputable def shortEvenRamp (N H h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ h ≤ H then evenRamp (N / 2) h else 0

private noncomputable def termEvenRamp (N H L h : ℕ) : ℝ :=
  if Nat.mod h 2 = 0 ∧ H < h ∧ N < h + L then evenRamp (N / 2) h else 0

/-- The middle-window truncated even ramp model has weighted band variance
O(N^(10/3)) with zero logarithmic factors. -/
theorem evenMidRamp_variance_band_bound (N H L : ℕ) (hN : 2 ≤ N)
    (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) (hL : L ≤ N)
    (hLpow : (L : ℝ) ≤ (N : ℝ) ^ (7 / 9 : ℝ)) :
    (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidRamp N H L)) ≤
      3 * (N : ℝ) ^ 3 + 24 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ) := by
  classical
  have hxpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hHN : H ≤ N := by
    have h := hH.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hdecomp (h : ℕ) :
      (evenMidRamp N H L h : ℂ) =
        (evenRamp (N / 2) h : ℂ) - (shortEvenRamp N H h : ℂ) - (termEvenRamp N H L h : ℂ) := by
    have hr : evenMidRamp N H L h =
        evenRamp (N / 2) h - shortEvenRamp N H h - termEvenRamp N H L h := by
      unfold evenMidRamp shortEvenRamp termEvenRamp
      by_cases hm : Nat.mod h 2 = 0
      · by_cases hh : h ≤ H
        · have hgt : ¬ H < h := by omega
          simp [hm, hh, hgt]
        · have hgt : H < h := by omega
          by_cases hl : h + L ≤ N
          · have hng : ¬ N < h + L := by omega
            simp [hm, hh, hgt, hl, hng]
          · have hg : N < h + L := by omega
            simp [hm, hh, hgt, hl, hg]
      · simp [evenRamp, hm]
    exact_mod_cast hr
  have h3sq (z₁ z₂ z₃ : ℂ) :
      ‖z₁ - z₂ - z₃‖ ^ 2 ≤ 3 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
    have htri : ‖z₁ - z₂ - z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
      calc
        ‖z₁ - z₂ - z₃‖ ≤ ‖z₁ - z₂‖ + ‖z₃‖ := norm_sub_le _ _
        _ ≤ (‖z₁‖ + ‖z₂‖) + ‖z₃‖ := add_le_add (norm_sub_le _ _) le_rfl
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hpow,
      sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₃‖)]
  have hshort_bd :
      (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖2 * charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2) ≤
        4 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ) := by
    have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
        ‖2 * charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2 =
          4 * ‖charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ‖ ^ 2 := by
      rw [norm_mul, real_char_norm_inv]
      norm_num
      ring
    have hset : (Ico 1 (1 + N)).filter (fun h => h ≤ H) = Ico 1 (1 + H) := by
      ext h
      simp only [mem_filter, mem_Ico]
      omega
    have hcoeff :
        (∑ h ∈ Ico 1 (1 + N), ‖(shortEvenRamp N H h : ℂ)‖ ^ 2) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ 2 := by
      calc
        _ = ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => h ≤ H), ‖(shortEvenRamp N H h : ℂ)‖ ^ 2 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro h _
          by_cases hh : h ≤ H <;> simp [shortEvenRamp, hh]
        _ ≤ ∑ _h ∈ Ico 1 (1 + H), (N : ℝ) ^ 2 := by
          rw [hset]
          apply sum_le_sum
          intro h _
          unfold shortEvenRamp evenRamp
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : N / 2 - h / 2 ≤ N)) 2
          · simp
          · simp
        _ = (H : ℝ) * (N : ℝ) ^ 2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
    have hscale : (N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (10 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hxpos]
      norm_num
    calc
      _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ‖ ^ 2 := by
        simp_rw [hfactor, mul_sum]
      _ ≤ 4 * (((Real.pi + 1) * N) *
          ∑ h ∈ Ico 1 (1 + N), ‖(shortEvenRamp N H h : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (band_char_sieve N N le_rfl _) (by norm_num)
      _ ≤ 4 * (((Real.pi + 1) * N) * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ 2)) := by gcongr
      _ = 4 * (Real.pi + 1) * ((N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [hscale]
  have hterm_bd :
      (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
        ‖2 * charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) ≤
        4 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ) := by
    have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
        ‖2 * charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2 =
          4 * ‖charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ‖ ^ 2 := by
      rw [norm_mul, real_char_norm_inv]
      norm_num
      ring
    have hsub : (Ico 1 (1 + N)).filter (fun h => N < h + L) ⊆ Ico (1 + (N - L)) (1 + N) := by
      intro h hh
      obtain ⟨hi, hlt⟩ := mem_filter.mp hh
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨by omega, h2⟩
    have hcoeff :
        (∑ h ∈ Ico 1 (1 + N), ‖(termEvenRamp N H L h : ℂ)‖ ^ 2) ≤ (L : ℝ) ^ 3 := by
      calc
        _ = ∑ h ∈ (Ico 1 (1 + N)).filter (fun h => N < h + L), ‖(termEvenRamp N H L h : ℂ)‖ ^ 2 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro h _
          by_cases hh : N < h + L <;> simp [termEvenRamp, hh]
        _ ≤ ∑ _h ∈ (Ico 1 (1 + N)).filter (fun h => N < h + L), (L : ℝ) ^ 2 := by
          apply sum_le_sum
          intro h hh
          have hlt : N < h + L := (mem_filter.mp hh).2
          unfold termEvenRamp evenRamp
          split_ifs with h1 h2
          · have hev := (nat_mod_two_eq_zero_iff h).mp h1.1
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast (show N / 2 - h / 2 ≤ L by omega)) 2
          · simp
          · simp
        _ ≤ ∑ _h ∈ Ico (1 + (N - L)) (1 + N), (L : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ = (((1 + N) - (1 + (N - L)) : ℕ) : ℝ) * (L : ℝ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
        _ = (L : ℝ) * (L : ℝ) ^ 2 := by
          have hnat : (1 + N) - (1 + (N - L)) = L := by omega
          rw [hnat]
        _ = _ := by ring
    have hscale : (N : ℝ) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3 = (N : ℝ) ^ (10 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
      norm_num
    calc
      _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ‖ ^ 2 := by
        simp_rw [hfactor, mul_sum]
      _ ≤ 4 * (((Real.pi + 1) * N) *
          ∑ h ∈ Ico 1 (1 + N), ‖(termEvenRamp N H L h : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (band_char_sieve N N le_rfl _) (by norm_num)
      _ ≤ 4 * (((Real.pi + 1) * N) * (L : ℝ) ^ 3) := by gcongr
      _ ≤ 4 * (((Real.pi + 1) * N) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3) := by gcongr
      _ = 4 * (Real.pi + 1) * ((N : ℝ) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3) := by ring
      _ = _ := by rw [hscale]
  have hsplit :
      (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidRamp N H L)) ≤
        3 * (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenRamp (N / 2))) +
        3 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ⁻¹‖ ^ 2) +
        3 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
          ‖2 * charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ⁻¹‖ ^ 2) := by
    have hrewrite (w : ℕ → ℝ) :
        (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q w) =
          ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q,
            ‖2 * charSum (fun h => (w h : ℂ)) 1 N q χ⁻¹‖ ^ 2 :=
      sum_congr rfl (fun q hq => (general_char_variance_identity N q (mem_filter.mp hq).2.1 w).symm)
    rw [hrewrite (evenMidRamp N H L), hrewrite (evenRamp (N / 2))]
    simp_rw [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro χ _
    have heq :
        2 * charSum (fun h => (evenMidRamp N H L h : ℂ)) 1 N q χ⁻¹ =
          2 * charSum (fun h => (evenRamp (N / 2) h : ℂ)) 1 N q χ⁻¹ -
          2 * charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ⁻¹ -
          2 * charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ⁻¹ := by
      unfold charSum
      simp_rw [hdecomp, sub_mul, sum_sub_distrib]
      ring
    rw [heq]
    linarith only [h3sq
      (2 * charSum (fun h => (evenRamp (N / 2) h : ℂ)) 1 N q χ⁻¹)
      (2 * charSum (fun h => (shortEvenRamp N H h : ℂ)) 1 N q χ⁻¹)
      (2 * charSum (fun h => (termEvenRamp N H L h : ℂ)) 1 N q χ⁻¹)]
  linarith only [hsplit, evenRamp_variance_band_bound N, hshort_bd, hterm_bd]

/-- Lower bound on the total mass of the middle-window even ramp model when
both cutoffs stay below N/4. -/
theorem evenMidRamp_total_mass_lower (N H L : ℕ) (hN : 16 ≤ N)
    (hH : H ≤ N / 4) (hL : L ≤ N / 4) :
    (N : ℝ) ^ 2 / 128 ≤ ∑ h ∈ Ico 1 (1 + N), evenMidRamp N H L h := by
  let K := Ico (N / 8 + 1) (N / 4 + 1)
  have hnonneg (h : ℕ) : 0 ≤ evenMidRamp N H L h := by
    unfold evenMidRamp evenRamp
    split_ifs <;> positivity
  have hmap : K.image (fun k => 2 * k) ⊆ Ico 1 (1 + N) := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hge (k : ℕ) (hk : k ∈ K) :
      ((N / 2 - N / 4 : ℕ) : ℝ) ≤ evenMidRamp N H L (2 * k) := by
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hm : Nat.mod (2 * k) 2 = 0 := nat_mod_two_mul k
    have hc1 : Nat.mod (2 * k) 2 = 0 ∧ H < 2 * k ∧ 2 * k + L ≤ N := ⟨hm, by omega, by omega⟩
    have hc2 : Nat.mod (2 * k) 2 = 0 ∧ 2 * k < 2 * (N / 2) := ⟨hm, by omega⟩
    rw [evenMidRamp, ite_eq_left hc1, evenRamp, ite_eq_left hc2]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    exact_mod_cast (show N / 2 - N / 4 ≤ N / 2 - k by omega)
  have hinj : Set.InjOn (fun k : ℕ => 2 * k) (K : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    dsimp only at heq
    omega
  have hprod : (N : ℝ) ^ 2 ≤ 128 * (((N / 4 - N / 8 : ℕ) : ℝ) * ((N / 2 - N / 4 : ℕ) : ℝ)) := by
    have h1 : N ≤ 16 * (N / 4 - N / 8) := by omega
    have h2 : N ≤ 8 * (N / 2 - N / 4) := by omega
    have hnat : N ^ 2 ≤ 128 * ((N / 4 - N / 8) * (N / 2 - N / 4)) := by
      have hm := Nat.mul_le_mul h1 h2
      calc
        N ^ 2 = N * N := sq N
        _ ≤ (16 * (N / 4 - N / 8)) * (8 * (N / 2 - N / 4)) := hm
        _ = _ := by ring
    exact_mod_cast hnat
  have hsum_lo :
      ((N / 4 - N / 8 : ℕ) : ℝ) * ((N / 2 - N / 4 : ℕ) : ℝ) ≤
        ∑ h ∈ Ico 1 (1 + N), evenMidRamp N H L h := by
    calc
      ((N / 4 - N / 8 : ℕ) : ℝ) * ((N / 2 - N / 4 : ℕ) : ℝ)
        = (K.card : ℝ) * ((N / 2 - N / 4 : ℕ) : ℝ) := by
          dsimp only [K]
          rw [Nat.card_Ico]
          have hsub : N / 4 + 1 - (N / 8 + 1) = N / 4 - N / 8 := by omega
          rw [hsub]
      _ = ∑ _k ∈ K, ((N / 2 - N / 4 : ℕ) : ℝ) := by simp
      _ ≤ ∑ k ∈ K, evenMidRamp N H L (2 * k) := sum_le_sum hge
      _ = ∑ h ∈ K.image (fun k => 2 * k), evenMidRamp N H L h := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmap (fun h _ _ => hnonneg h)
  linarith only [hprod, hsum_lo]

/-- Master reduction combining odd-gap elimination, short-gap cutoff (H <= N^(1/3)),
terminal-gap cutoff (L <= N^(7/9)), mass-matched middle-window even-ramp subtraction,
and GapResidueKernel's zero-total signed congruence cross decomposition. -/
theorem dispersion_le_middle_normalized_cross (N H L : ℕ) (hN : 17 ≤ N)
    (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) (hH4 : H ≤ N / 4)
    (hL : L ≤ N / 4) (hLpow : (L : ℝ) ≤ (N : ℝ) ^ (7 / 9 : ℝ)) :
    let ρ := normalizedGapResidual N (evenMidWeight N H L) (evenMidRamp N H L)
    (∑ h ∈ Ico 1 (1 + N), ρ h) = 0 ∧
    (∀ h : ℕ, ¬ (Nat.mod h 2 = 0 ∧ H < h ∧ h + L ≤ N) → ρ h = 0) ∧
    dispersion N ≤
      16 * (Real.pi + 1) * (Real.log 2) ^ 2 * (N : ℝ) ^ 2 * (Real.log N) ^ 2 +
      32 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ) * (Real.log N) ^ 4 +
      8 * (128 * (Real.log 4 + 4) ^ 2) ^ 2 *
        (3 * (N : ℝ) ^ 3 + 24 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ)) +
      8 * ∑ q ∈ band N, (q.totient : ℝ) *
        (2 * gapUnitSquareMass N q ρ +
          gapCongruenceCross N q 1 ρ +
          gapCongruenceCross N q (-1) ρ) := by
  classical
  dsimp only
  let ρ := normalizedGapResidual N (evenMidWeight N H L) (evenMidRamp N H L)
  let c := gapMassScale N (evenMidWeight N H L) (evenMidRamp N H L)
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hden_lo := evenMidRamp_total_mass_lower N H L (by omega) hH4 hL
  have hden_pos : 0 < ∑ h ∈ Ico 1 (1 + N), evenMidRamp N H L h :=
    lt_of_lt_of_le (by positivity) hden_lo
  refine ⟨normalized_gap_zero_total N (evenMidWeight N H L) (evenMidRamp N H L) hden_pos.ne', ?_, ?_⟩
  · intro h hout
    simp [normalizedGapResidual, evenMidWeight, evenMidRamp, hout]
  · have hnum0 : 0 ≤ ∑ h ∈ Ico 1 (1 + N), evenMidWeight N H L h := by
      apply sum_nonneg
      intro h _
      unfold evenMidWeight
      split_ifs
      · exact gapWeight_nonneg N h
      · exact le_rfl
    have hnum_le :
        (∑ h ∈ Ico 1 (1 + N), evenMidWeight N H L h) ≤ ((Real.log 4 + 4) * (N : ℝ)) ^ 2 := by
      have hmid_le :
          (∑ h ∈ Ico 1 (1 + N), evenMidWeight N H L h) ≤
            ∑ h ∈ Ico 1 (1 + N), evenGapWeight N h := by
        apply sum_le_sum
        intro h _
        unfold evenMidWeight evenGapWeight
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 h1.1
        · exact gapWeight_nonneg N h
        · exact le_rfl
      exact hmid_le.trans (evenGapWeight_total_mass_le N)
    have hc0 : 0 ≤ c := div_nonneg hnum0 hden_pos.le
    have hcle : c ≤ 128 * (Real.log 4 + 4) ^ 2 := by
      dsimp only [c, gapMassScale]
      rw [div_le_iff₀ hden_pos]
      calc
        (∑ h ∈ Ico 1 (1 + N), evenMidWeight N H L h)
          ≤ ((Real.log 4 + 4) * (N : ℝ)) ^ 2 := hnum_le
        _ = (128 * (Real.log 4 + 4) ^ 2) * ((N : ℝ) ^ 2 / 128) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden_lo (by positivity)
    have hcsq : c ^ 2 ≤ (128 * (Real.log 4 + 4) ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
    have hvar_split :
        (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidWeight N H L)) ≤
          2 * c ^ 2 * (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidRamp N H L)) +
          2 * ∑ q ∈ band N, (q.totient : ℝ) *
            (2 * gapUnitSquareMass N q ρ +
              gapCongruenceCross N q 1 ρ +
              gapCongruenceCross N q (-1) ρ) := by
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      have h2q := band_two_lt hN hq
      have hres := signedClassVariance_le_residual N q (evenMidWeight N H L)
        (fun h => c * evenMidRamp N H L h)
      rw [signed_class_variance_smul] at hres
      have hcross := signed_variance_cross_upper N q hp h2q ρ
      have hcomb :
          signedClassVariance N q (evenMidWeight N H L) ≤
            2 * (c ^ 2 * signedClassVariance N q (evenMidRamp N H L)) +
            2 * (2 * gapUnitSquareMass N q ρ +
              gapCongruenceCross N q 1 ρ +
              gapCongruenceCross N q (-1) ρ) := by
        change signedClassVariance N q (evenMidWeight N H L) ≤
          2 * (c ^ 2 * signedClassVariance N q (evenMidRamp N H L)) +
          2 * signedClassVariance N q ρ at hres
        linarith only [hres, hcross]
      calc
        (q.totient : ℝ) * signedClassVariance N q (evenMidWeight N H L)
          ≤ (q.totient : ℝ) * (2 * (c ^ 2 * signedClassVariance N q (evenMidRamp N H L)) +
              2 * (2 * gapUnitSquareMass N q ρ +
                gapCongruenceCross N q 1 ρ +
                gapCongruenceCross N q (-1) ρ)) :=
          mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
        _ = _ := by ring
    have hmodel_nonneg :
        0 ≤ ∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidRamp N H L) :=
      sum_nonneg (fun q _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))
    have hmodel_bd :
        c ^ 2 * (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q (evenMidRamp N H L)) ≤
          (128 * (Real.log 4 + 4) ^ 2) ^ 2 *
            (3 * (N : ℝ) ^ 3 + 24 * (Real.pi + 1) * (N : ℝ) ^ (10 / 3 : ℝ)) :=
      mul_le_mul hcsq (evenMidRamp_variance_band_bound N H L (by omega) hH (by omega) hLpow)
        hmodel_nonneg (sq_nonneg _)
    have hbase := dispersion_le_even_mid_variance N H L (by omega) hH (by omega) hLpow
    linarith only [hbase, hvar_split, hmodel_bd]

private theorem even_gap_congruence_half {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : Nat.mod h 2 = 0) (hk : Nat.mod k 2 = 0) (sign : ZMod q) :
    (h : ZMod q) = sign * (k : ZMod q) ↔
      ((h / 2 : ℕ) : ZMod q) = sign * ((k / 2 : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have he := congrArg ZMod.val hz
    have hcast : (2 : ZMod q) = ((2 : ℕ) : ZMod q) := by norm_num
    rw [hcast, ZMod.val_natCast_of_lt hq, ZMod.val_zero] at he
    omega
  have hheq : 2 * (h / 2) = h := (nat_mod_two_eq_zero_iff h).mp hh
  have hkeq : 2 * (k / 2) = k := (nat_mod_two_eq_zero_iff k).mp hk
  have h1 : (h : ZMod q) = 2 * ((h / 2 : ℕ) : ZMod q) := by
    calc
      _ = ((2 * (h / 2) : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) hheq.symm
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  have h2' : (k : ZMod q) = 2 * ((k / 2 : ℕ) : ZMod q) := by
    calc
      _ = ((2 * (k / 2) : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) hkeq.symm
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  conv_lhs => rw [h1, h2', mul_left_comm sign]
  exact ⟨mul_left_cancel₀ h2, fun he => congrArg ((2 : ZMod q) * ·) he⟩

private theorem close_even_gaps_ne_congruent {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : Nat.mod h 2 = 0) (hk : Nat.mod k 2 = 0) (hlt : h < k) (hshort : k - h < 2 * q) :
    (h : ZMod q) ≠ (k : ZMod q) := by
  have hheq : 2 * (h / 2) = h := (nat_mod_two_eq_zero_iff h).mp hh
  have hkeq : 2 * (k / 2) = k := (nat_mod_two_eq_zero_iff k).mp hk
  intro he
  have hf := (even_gap_congruence_half hp hq hh hk 1).1 (by simpa using he)
  rw [one_mul] at hf
  have hd : (((k / 2 - h / 2 : ℕ) : ZMod q)) = 0 := by
    rw [Nat.cast_sub (by omega : h / 2 ≤ k / 2), hf, sub_self]
  have hv := congrArg ZMod.val hd
  rw [ZMod.val_natCast_of_lt (by omega : k / 2 - h / 2 < q), ZMod.val_zero] at hv
  omega

private theorem small_even_gap_sum_ne_opposite {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : Nat.mod h 2 = 0) (hk : Nat.mod k 2 = 0) (hpos : 0 < h + k) (hshort : h + k < 2 * q) :
    (h : ZMod q) ≠ -(k : ZMod q) := by
  have hheq : 2 * (h / 2) = h := (nat_mod_two_eq_zero_iff h).mp hh
  have hkeq : 2 * (k / 2) = k := (nat_mod_two_eq_zero_iff k).mp hk
  intro he
  have hf := (even_gap_congruence_half hp hq hh hk (-1)).1 (by simpa using he)
  rw [neg_one_mul] at hf
  have hz : (((h / 2 + k / 2 : ℕ) : ZMod q)) = 0 := by
    rw [Nat.cast_add, hf, neg_add_cancel]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega : h / 2 + k / 2 < q), ZMod.val_zero] at hv
  omega

/-- On any window of width less than 2q (hence on any window of width less than
sqrt(N) uniformly across band N), all same-sign even-gap collisions vanish
identically. -/
theorem window_same_sign_cross_vanishing (N q A : ℕ) (hp : q.Prime) (hq : 2 < q) (w : ℕ → ℝ)
    (hsupp : ∀ h : ℕ, w h ≠ 0 → Nat.mod h 2 = 0 ∧ A ≤ h ∧ h < A + 2 * q) :
    gapCongruenceCross N q 1 w = 0 := by
  classical
  unfold gapCongruenceCross
  apply sum_eq_zero
  intro h _
  apply sum_eq_zero
  intro k hk
  have hne : k ≠ h := (mem_erase.mp hk).1
  by_cases hwh : w h = 0
  · simp [hwh]
  · by_cases hwk : w k = 0
    · simp [hwk]
    · obtain ⟨hhe, hhA, hhB⟩ := hsupp h hwh
      obtain ⟨hke, hkA, hkB⟩ := hsupp k hwk
      have hnot : (h : ZMod q) ≠ (1 : ZMod q) * (k : ZMod q) := by
        rw [one_mul]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (close_even_gaps_ne_congruent hp hq hke hhe hlt (by omega)).symm
        · exact close_even_gaps_ne_congruent hp hq hhe hke hgt (by omega)
      exact ite_eq_right (fun hcond => hnot hcond.2)

/-- For even-supported weights below q, both same-sign and opposite-sign
off-diagonal collisions and all nonunit masses vanish identically. -/
theorem short_even_both_cross_vanishing (N q : ℕ) (hp : q.Prime) (hq : 2 < q) (w : ℕ → ℝ)
    (hsupp : ∀ h : ℕ, w h ≠ 0 → Nat.mod h 2 = 0 ∧ h < q) :
    gapCongruenceCross N q 1 w = 0 ∧
    gapCongruenceCross N q (-1) w = 0 ∧
    gapNonunitMass N q w = 0 := by
  classical
  refine ⟨window_same_sign_cross_vanishing N q 0 hp hq w (fun h hw => by
    obtain ⟨he, hlt⟩ := hsupp h hw
    exact ⟨he, Nat.zero_le h, by omega⟩), ?_, ?_⟩
  · unfold gapCongruenceCross
    apply sum_eq_zero
    intro h hh
    have hpos : 1 ≤ h := (mem_Ico.mp hh).1
    apply sum_eq_zero
    intro k _
    by_cases hwh : w h = 0
    · simp [hwh]
    · by_cases hwk : w k = 0
      · simp [hwk]
      · obtain ⟨hhe, hhlt⟩ := hsupp h hwh
        obtain ⟨hke, hklt⟩ := hsupp k hwk
        have hnot : (h : ZMod q) ≠ (-1 : ZMod q) * (k : ZMod q) := by
          rw [neg_one_mul]
          exact small_even_gap_sum_ne_opposite hp hq hhe hke (by omega) (by omega)
        exact ite_eq_right (fun hcond => hnot hcond.2)
  · unfold gapNonunitMass
    apply sum_eq_zero
    intro h hh
    obtain ⟨hI, hnu⟩ := mem_filter.mp hh
    have hpos : 1 ≤ h := (mem_Ico.mp hI).1
    by_contra hne
    obtain ⟨_, hlt⟩ := hsupp h hne
    have hcop : h.Coprime q :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
    exact hnu ((ZMod.isUnit_iff_coprime h q).mpr hcop)

/-- Sharp Large-Sieve-free dispersion bound for any even-supported weight on
gaps h < sqrt(N)/2: collision vanishing gives constant 2 instead of 4(pi+1). -/
theorem short_even_band_dispersion_sharp (N : ℕ) (hN : 17 ≤ N) (w : ℕ → ℝ)
    (hsupp : ∀ h : ℕ, w h ≠ 0 → Nat.mod h 2 = 0 ∧ 2 * h < N.sqrt) :
    (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q w) ≤
      2 * (N : ℝ) * ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2 := by
  classical
  have hterm :
      ∀ q ∈ band N, signedClassVariance N q w ≤ 2 * ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2 := by
    intro q hq
    have hp := (mem_filter.mp hq).2.1
    have h2q := band_two_lt hN hq
    have hband := (mem_filter.mp hq).2.2
    have hsqrt_le : N.sqrt ≤ 2 * q := by
      have h1 : N.sqrt ^ 2 ≤ (2 * q) ^ 2 := by
        calc
          N.sqrt ^ 2 ≤ N := Nat.sqrt_le' N
          _ ≤ 4 * q ^ 2 := hband
          _ = (2 * q) ^ 2 := by ring
      nlinarith
    have hqsupp : ∀ h : ℕ, w h ≠ 0 → Nat.mod h 2 = 0 ∧ h < q := by
      intro h hw
      obtain ⟨he, hlt⟩ := hsupp h hw
      exact ⟨he, by omega⟩
    obtain ⟨hc1, hcm1, _⟩ := short_even_both_cross_vanishing N q hp h2q w hqsupp
    have hup := signed_variance_cross_upper N q hp h2q w
    rw [hc1, hcm1, add_zero, add_zero] at hup
    have hunit : gapUnitSquareMass N q w ≤ ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    linarith only [hup, hunit]
  have hphi_sum : (∑ q ∈ band N, (q.totient : ℝ)) ≤ (N : ℝ) := by
    have hcard : ((band N).card : ℝ) ≤ (N.sqrt : ℝ) := by
      have hn : (band N).card ≤ N.sqrt := by
        have h := card_filter_le (s := Icc 2 N.sqrt) (p := fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
        rw [Nat.card_Icc] at h
        exact h.trans (by omega)
      exact_mod_cast hn
    have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    calc
      (∑ q ∈ band N, (q.totient : ℝ))
        ≤ ∑ _q ∈ band N, (N.sqrt : ℝ) := by
          apply sum_le_sum
          intro q hq
          have hqN := (mem_Icc.mp (mem_filter.mp hq).1).2
          exact_mod_cast (Nat.totient_le q).trans hqN
      _ = ((band N).card : ℝ) * (N.sqrt : ℝ) := by simp
      _ ≤ (N.sqrt : ℝ) * (N.sqrt : ℝ) := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
      _ = (N.sqrt : ℝ) ^ 2 := by ring
      _ ≤ _ := hsq
  calc
    (∑ q ∈ band N, (q.totient : ℝ) * signedClassVariance N q w)
      ≤ ∑ q ∈ band N, (q.totient : ℝ) * (2 * ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2) :=
        sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hterm q hq) (Nat.cast_nonneg _))
    _ = (∑ q ∈ band N, (q.totient : ℝ)) * (2 * ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2) :=
        (sum_mul ..).symm
    _ ≤ (N : ℝ) * (2 * ∑ h ∈ Ico 1 (1 + N), (w h) ^ 2) :=
        mul_le_mul_of_nonneg_right hphi_sum (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by ring

/-! ### Pillar 5: Short-divisor reduction and general-sequence sharpness obstruction -/

/-- Using Task17c98b0d6f0fe45a4673b5ae, bounding the complementary long Möbius
divisor sum (d^6 > N) implies the exact frozen WorstNumeratorQuadraticMean target. -/
theorem short_divisor_reduction_to_frozen
    (hLong :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let long := fun (N : ℕ) (x : ℝ) => ∑ m ∈ range N,
        ((∑ d ∈ m.divisors.filter (fun d => ¬ d ^ 6 ≤ N), w d : ℝ) : ℂ) * E m x
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
        (∑ q ∈ band N, ‖long N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  classical
  dsimp only
  let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  let short := fun (N : ℕ) (x : ℝ) => ∑ m ∈ range N,
    ((∑ d ∈ m.divisors.filter (fun d => d ^ 6 ≤ N), w d : ℝ) : ℂ) * E m x
  let long := fun (N : ℕ) (x : ℝ) => ∑ m ∈ range N,
    ((∑ d ∈ m.divisors.filter (fun d => ¬ d ^ 6 ≤ N), w d : ℝ) : ℂ) * E m x
  have hsplit (N : ℕ) (x : ℝ) : short N x + long N x = -expSum N mangoldt x := by
    dsimp only [short, long, expSum, mangoldt, E]
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m _
    rw [← add_mul, ← Complex.ofReal_add, sum_filter_add_sum_filter_not]
    have hid : (∑ d ∈ m.divisors, w d) = -ArithmeticFunction.vonMangoldt m :=
      ArithmeticFunction.sum_moebius_mul_log_eq
    rw [hid, Complex.ofReal_neg, neg_mul]
  intro η hη
  obtain ⟨T₁, hT₁⟩ := Conjectures.Cuts.Task17c98b0d6f0fe45a4673b5ae
  obtain ⟨T₂, hT₂⟩ := hLong (η / 2) (by positivity)
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (4 : ℝ)))
  refine ⟨max (max T₁ T₂) T₃, ?_⟩
  intro N hN₀ hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hshort_sum : (∑ q ∈ band N, ‖short N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ (23 / 12 : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ band N, ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro q hq
        have hp := (mem_filter.mp hq).2.1
        obtain ⟨hlt, hcop⟩ := ha q hp
        exact pow_le_pow_left₀ (norm_nonneg _) (hT₁ N (by omega) hN q hq (a q) hlt hcop) 2
      _ = ((band N).card : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 := by simp
      _ ≤ Real.sqrt N * ((N : ℝ) ^ (17 / 24 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (band_card_le_sqrt N) (sq_nonneg _)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (17 / 24 : ℝ) * (N : ℝ) ^ (17 / 24 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, sq]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hlong_sum : (∑ q ∈ band N, ‖long N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) :=
    hT₂ N (by omega) hN a ha
  have hmono : (N : ℝ) ^ (23 / 12 : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hterm (q : ℕ) :
      ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ≤
        2 * ‖short N ((a q : ℝ) / q)‖ ^ 2 + 2 * ‖long N ((a q : ℝ) / q)‖ ^ 2 := by
    have htri := norm_add_le (short N ((a q : ℝ) / q)) (long N ((a q : ℝ) / q))
    rw [hsplit, norm_neg] at htri
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖short N ((a q : ℝ) / q)‖ - ‖long N ((a q : ℝ) / q)‖)]
  change energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η)
  calc
    energy N a mangoldt
      ≤ ∑ q ∈ band N, (2 * ‖short N ((a q : ℝ) / q)‖ ^ 2 + 2 * ‖long N ((a q : ℝ) / q)‖ ^ 2) :=
        sum_le_sum (fun q _ => hterm q)
    _ = 2 * (∑ q ∈ band N, ‖short N ((a q : ℝ) / q)‖ ^ 2) +
        2 * (∑ q ∈ band N, ‖long N ((a q : ℝ) / q)‖ ^ 2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 4 * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) := by linarith only [hshort_sum, hlong_sum, hmono]
    _ ≤ (N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((23 : ℝ) / 12 + η / 2) :=
      mul_le_mul_of_nonneg_right (hT₃ N (by omega)) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- Formal sharpness obstruction: for any nonempty band modulus and any numerator
choice, a unit-modulus sequence (L2 energy N) already attains energy at least N^2.
Thus beating N^2 necessarily uses arithmetic cancellation beyond L2 norms. -/
theorem general_sequence_large_sieve_sharpness (N : ℕ) (a : ℕ → ℕ) (q₀ : ℕ)
    (hq₀ : q₀ ∈ band N) :
    ∃ c : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ = 1) ∧
      (∑ m ∈ range N, ‖c m‖ ^ 2) = (N : ℝ) ∧
      (N : ℝ) ^ 2 ≤ energy N a c := by
  let x₀ : ℝ := (a q₀ : ℝ) / (q₀ : ℝ)
  let c : ℕ → ℂ := fun m =>
    Complex.exp (((-(2 * Real.pi * (m : ℝ) * x₀) : ℝ) : ℂ) * Complex.I)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro m
    exact Complex.norm_exp_ofReal_mul_I _
  · have hnorm (m : ℕ) : ‖c m‖ ^ 2 = 1 := by
      dsimp only [c]
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [hnorm]
    simp
  · have hval : expSum N c x₀ = (N : ℂ) := by
      unfold expSum
      have hterm (m : ℕ) :
          c m * Complex.exp (((2 * Real.pi * (m : ℝ) * x₀ : ℝ) : ℂ) * Complex.I) = 1 := by
        dsimp only [c]
        rw [← Complex.exp_add]
        have hz : (((-(2 * Real.pi * (m : ℝ) * x₀) : ℝ) : ℂ) * Complex.I) +
            (((2 * Real.pi * (m : ℝ) * x₀ : ℝ) : ℂ) * Complex.I) = 0 := by
          push_cast
          ring
        rw [hz, Complex.exp_zero]
      simp_rw [hterm]
      simp
    have hsingle : ‖expSum N c x₀‖ ^ 2 ≤ energy N a c :=
      single_le_sum (s := band N) (f := fun q => ‖expSum N c ((a q : ℝ) / q)‖ ^ 2)
        (fun _ _ => sq_nonneg _) hq₀
    rw [hval, Complex.norm_natCast] at hsingle
    exact hsingle

end GoldbachDispersionProgress
