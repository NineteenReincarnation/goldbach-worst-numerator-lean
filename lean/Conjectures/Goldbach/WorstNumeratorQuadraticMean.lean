import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

/-!
For one chosen reduced fraction per prime denominator, the additive large sieve
gives the desired estimate for η greater than 1/12. For the remaining exponents
we bound the contribution of higher prime powers and count the numerators
at which a large share of a modulus's Fourier energy can concentrate.
For prime weights a character expansion identifies the remaining dispersion
with a centered fourth moment. The finite character orthogonality and Gauss
sum formulas used here are from the community multiplicative large sieve.
-/

namespace GoldbachWorstNumerator

open Finset

def band (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)

noncomputable def expSum (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ range N, c m * Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)

noncomputable def energy (N : ℕ) (a : ℕ → ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ q ∈ band N, ‖expSum N c ((a q : ℝ) / q)‖ ^ 2

def reduced (a : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q

noncomputable def mangoldt (m : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt m : ℝ)

def numerators (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)

noncomputable def denominatorEnergy (N q : ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ b ∈ numerators q, ‖expSum N c ((b : ℝ) / q)‖ ^ 2

private theorem denominatorEnergy_nonneg (N q : ℕ) (c : ℕ → ℂ) :
    0 ≤ denominatorEnergy N q c :=
  sum_nonneg (fun _ _ => sq_nonneg _)

private theorem band_subset (N : ℕ) : band N ⊆ Icc 1 N.sqrt := by
  intro q hq
  obtain ⟨h₂, hQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact mem_Icc.mpr ⟨by omega, hQ⟩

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

theorem selected_large_sieve (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (c : ℕ → ℂ) :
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

theorem mangoldt_energy (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (hN : 2 ≤ N) :
    energy N a mangoldt ≤ (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N := by
  calc
    _ ≤ _ := selected_large_sieve N a ha mangoldt
    _ ≤ ((Real.pi + 1) * N) * ((Real.log 4 + 4) * N * Real.log N) :=
      mul_le_mul_of_nonneg_left (mangoldt_weights N hN) (by positivity)
    _ = _ := by ring

/-- The target power, with one logarithm, for fractions contributing at most
an N^(-1/12) share of their own denominator's energy. -/
theorem small_share_energy (N : ℕ) (a : ℕ → ℕ) (Q : Finset ℕ) (hN : 2 ≤ N)
    (hQ : Q ⊆ band N)
    (hshare : ∀ q ∈ Q, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2 ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)) * denominatorEnergy N q mangoldt) :
    (∑ q ∈ Q, ‖expSum N mangoldt ((a q : ℝ) / q)‖ ^ 2) ≤
      (Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let s := (N : ℝ) ^ (-(1 / 12 : ℝ))
  have hs : 0 ≤ s := Real.rpow_nonneg hx.le _
  have hscale : s * (N : ℝ) ^ 2 = (N : ℝ) ^ (23 / 12 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hx]
    norm_num
  have htot : (∑ q ∈ Q, denominatorEnergy N q mangoldt) ≤
      ((Real.pi + 1) * N) * ((Real.log 4 + 4) * N * Real.log N) := by
    calc
      _ ≤ ∑ q ∈ Icc 1 N.sqrt, denominatorEnergy N q mangoldt :=
        sum_le_sum_of_subset_of_nonneg (fun q hq => band_subset N (hQ hq))
          (fun q _ _ => denominatorEnergy_nonneg N q mangoldt)
      _ ≤ _ := (full_large_sieve N mangoldt).trans
        (mul_le_mul_of_nonneg_left (mangoldt_weights N hN) (by positivity))
  calc
    _ ≤ ∑ q ∈ Q, s * denominatorEnergy N q mangoldt := sum_le_sum hshare
    _ = s * ∑ q ∈ Q, denominatorEnergy N q mangoldt := (mul_sum ..).symm
    _ ≤ s * (((Real.pi + 1) * N) * ((Real.log 4 + 4) * N * Real.log N)) :=
      mul_le_mul_of_nonneg_left htot hs
    _ = (Real.pi + 1) * (Real.log 4 + 4) * (s * (N : ℝ) ^ 2) * Real.log N := by ring
    _ = _ := by rw [hscale]

/-- Taking R equal to N^(1/12) bounds the number of remaining numerators per modulus. -/
theorem large_share_count (N q : ℕ) (c : ℕ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (B : Finset ℕ) (hB : B ⊆ numerators q)
    (hbig : ∀ b ∈ B, denominatorEnergy N q c < R * ‖expSum N c ((b : ℝ) / q)‖ ^ 2) :
    (B.card : ℝ) ≤ R := by
  by_cases hne : B.Nonempty
  · have htotal : (∑ b ∈ B, ‖expSum N c ((b : ℝ) / q)‖ ^ 2) ≤ denominatorEnergy N q c :=
      sum_le_sum_of_subset_of_nonneg hB (fun b _ _ => sq_nonneg _)
    have hlt : (B.card : ℝ) * denominatorEnergy N q c < R * denominatorEnergy N q c := by
      calc
        _ = ∑ _b ∈ B, denominatorEnergy N q c := by simp
        _ < ∑ b ∈ B, R * ‖expSum N c ((b : ℝ) / q)‖ ^ 2 :=
          sum_lt_sum_of_nonempty hne hbig
        _ = R * ∑ b ∈ B, ‖expSum N c ((b : ℝ) / q)‖ ^ 2 := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left htotal hR
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h.le (denominatorEnergy_nonneg N q c))) hlt
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hR

theorem bound_for_eta_gt_one_twelfth (η : ℝ) (hη : (1 : ℝ) / 12 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      energy N a mangoldt ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + η) := by
  let C : ℝ := (Real.pi + 1) * (Real.log 4 + 4)
  let d : ℝ := (23 : ℝ) / 12 + η - 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < d := by dsimp [d]; linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / C) * ‖(N : ℝ) ^ d‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hd).bound (by positivity))
  obtain ⟨N₀, H⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN a ha
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := H N hN₀
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N by omega))), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx.le d)] at hl
  have hClog : C * Real.log N ≤ (N : ℝ) ^ d := by
    calc
      _ ≤ C * (1 / C * (N : ℝ) ^ d) := mul_le_mul_of_nonneg_left hl hC.le
      _ = _ := by field_simp
  have hsplit : (23 : ℝ) / 12 + η = 2 + d := by dsimp [d]; ring
  calc
    _ ≤ C * (N : ℝ) ^ 2 * Real.log N := mangoldt_energy N a ha hN
    _ = (N : ℝ) ^ 2 * (C * Real.log N) := by ring
    _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hClog (sq_nonneg _)
    _ = _ := by rw [hsplit, Real.rpow_add hx, Real.rpow_two]

noncomputable def primeWeight (m : ℕ) : ℂ := if m.Prime then mangoldt m else 0

noncomputable def higherPowerWeight (m : ℕ) : ℂ := if m.Prime then 0 else mangoldt m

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

theorem higherPower_energy (N : ℕ) (a : ℕ → ℕ) (ha : reduced a) (hN : 2 ≤ N) :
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

theorem energy_le_prime_and_higherPower (N : ℕ) (a : ℕ → ℕ) :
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

theorem higherPower_eventually :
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

/-- A bound for the primes alone implies the exact conclusion in the task receipt. -/
theorem primes_suffice
    (hp : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, reduced a → energy N a primeWeight ≤ (N : ℝ) ^ (23 / 12 + δ)) :
    let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η) := by
  dsimp only
  intro η hη
  let δ := η / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K₁, h₁⟩ := hp δ hd
  obtain ⟨K₂, h₂⟩ := higherPower_eventually
  obtain ⟨K₃, h₃⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (4 : ℝ)))
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro N hK hN a ha
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos : (0 : ℝ) < N := zero_lt_one.trans_le hx
  have hprime := h₁ N (by omega) hN a ha
  have hpower := (h₂ N (by omega) hN a ha).trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (7 / 4 : ℝ) ≤ 23 / 12 + δ))
  change energy N a mangoldt ≤ _
  calc
    _ ≤ 2 * energy N a primeWeight + 2 * energy N a higherPowerWeight :=
      energy_le_prime_and_higherPower N a
    _ ≤ 4 * (N : ℝ) ^ (23 / 12 + δ) := by linarith only [hprime, hpower]
    _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (23 / 12 + δ) :=
      mul_le_mul_of_nonneg_right (h₃ N (by omega)) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos]; congr 1; dsimp [δ]; ring

/-- A bounded change of the prime weights on any set of at most N^(11/12)
indices contributes at most the target power times two logarithms. -/
theorem sparse_prime_terms (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) (ha : reduced a)
    (T : Finset ℕ) (w : ℕ → ℂ) (hw : ∀ m ∈ T, ‖w m‖ ≤ 1)
    (hT : (T.card : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ)) :
    energy N a (fun m => if m ∈ T then w m * primeWeight m else 0) ≤
      (Real.pi + 1) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N ^ 2 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  let B := (range N).filter (fun m => m ∈ T)
  have hcard : (B.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast card_le_card (show B ⊆ T from fun _ hm => (mem_filter.mp hm).2)
  have hweights : (∑ m ∈ range N, ‖if m ∈ T then w m * primeWeight m else 0‖ ^ 2) ≤
      (N : ℝ) ^ (11 / 12 : ℝ) * Real.log N ^ 2 := by
    calc
      _ = ∑ m ∈ B, ‖w m * primeWeight m‖ ^ 2 := by
        dsimp only [B]
        rw [sum_filter]
        apply sum_congr rfl
        intro m _
        by_cases ht : m ∈ T <;> simp [ht]
      _ ≤ ∑ _m ∈ B, Real.log N ^ 2 := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hr, ht⟩ := mem_filter.mp hm
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (hw m ht)).trans
        by_cases hp : m.Prime
        · rw [primeWeight, ite_eq_left hp, mangoldt, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact weight_le_log hr
        · simpa [primeWeight, hp] using hlog
      _ = (B.card : ℝ) * Real.log N ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard.trans hT) (sq_nonneg _)
  calc
    _ ≤ _ := selected_large_sieve N a ha _
    _ ≤ ((Real.pi + 1) * N) * ((N : ℝ) ^ (11 / 12 : ℝ) * Real.log N ^ 2) :=
      mul_le_mul_of_nonneg_left hweights (by positivity)
    _ = (Real.pi + 1) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ)) * Real.log N ^ 2 := by
      rw [Real.rpow_one]
      ring
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

namespace PrimeDifferences

open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open scoped ComplexConjugate

noncomputable local instance (q : ℕ) : Fintype (ZMod q)ˣ := unitFintype q

noncomputable def primeAtUnit (N q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  expSum N primeWeight ((u.val.val : ℝ) / q)

/-- Multiplicative Fourier coefficient of the square of the prime exponential sum. -/
noncomputable def coefficient (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  unitCharSum (fun u => ((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ)) χ

/-- Contribution of a set of characters at a specified numerator. -/
noncomputable def contribution (N q b : ℕ) (E : Finset (DirichletCharacter ℂ q)) : ℂ :=
  (∑ χ ∈ E, coefficient N q χ * star (χ (b : ZMod q))) / (q.totient : ℂ)

theorem contribution_univ (N q b : ℕ) (hb : b < q) (hc : b.Coprime q) :
    contribution N q b univ = ((‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime b hc
  let W (v : (ZMod q)ˣ) : ℂ := ((‖primeAtUnit N q v‖ ^ 2 : ℝ) : ℂ)
  have hu : (u : ZMod q) = (b : ZMod q) := ZMod.coe_unitOfCoprime _ _
  have huv : u.val.val = b := by rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  have hphi : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hsum : (∑ χ : DirichletCharacter ℂ q, coefficient N q χ * star (χ (b : ZMod q))) =
      W u * (q.totient : ℂ) := by
    change (∑ χ : DirichletCharacter ℂ q,
      (∑ v : (ZMod q)ˣ, W v * χ (v : ZMod q)) * star (χ (b : ZMod q))) = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← hu]
    have hinner (v : (ZMod q)ˣ) :
        (∑ χ : DirichletCharacter ℂ q, W v * χ (v : ZMod q) * star (χ (u : ZMod q))) =
          W v * (if u = v then (q.totient : ℂ) else 0) := by
      rw [← charOrthUnits u v, Finset.mul_sum]
      apply sum_congr rfl
      intro χ _
      ring
    simp_rw [hinner]
    simp [mul_ite]
  unfold contribution
  rw [hsum, mul_div_cancel_right₀ _ hphi]
  dsimp only [W, primeAtUnit]
  rw [huv]

theorem coefficient_le (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖coefficient N q χ‖ ≤ denominatorEnergy N q primeWeight := by
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, ‖((‖primeAtUnit N q u‖ ^ 2 : ℝ) : ℂ) * χ (u : ZMod q)‖ :=
      norm_sum_le _ _
    _ = ∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 2 := by
      apply sum_congr rfl
      intro u _
      rw [norm_mul, χ.unit_norm_eq_one u, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖primeAtUnit N q u‖)]
    _ = _ := sum_units_val q (fun b => ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2)

theorem contribution_le (N q b : ℕ) [NeZero q] (E : Finset (DirichletCharacter ℂ q)) :
    ‖contribution N q b E‖ ≤
      ((E.card : ℝ) / q.totient) * denominatorEnergy N q primeWeight := by
  have hsum : ‖∑ χ ∈ E, coefficient N q χ * star (χ (b : ZMod q))‖ ≤
      (E.card : ℝ) * denominatorEnergy N q primeWeight := by
    calc
      _ ≤ ∑ χ ∈ E, ‖coefficient N q χ * star (χ (b : ZMod q))‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ E, denominatorEnergy N q primeWeight := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
          (coefficient_le N q χ)
      _ = _ := by simp
  rw [contribution, norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((E.card : ℝ) * denominatorEnergy N q primeWeight) / q.totient :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem band_totient {N q : ℕ} (hq : q ∈ band N) :
    Real.sqrt N ≤ 4 * (q.totient : ℝ) := by
  obtain ⟨hi, hp, hsize⟩ := mem_filter.mp hq
  have ht : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hn : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hsize
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hsqrt : Real.sqrt N ≤ 2 * (q : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_nonneg (N : ℝ)]
  linarith

private theorem prime_total (N : ℕ) (hN : 2 ≤ N) :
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

/-- Any choice of at most N^(5/12) characters per denominator costs the target
power times a single logarithm, uniformly in the choice of the numerator. -/
theorem sparse_contributions (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hE : ∀ q ∈ band N, ((E q).card : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ)) :
    (∑ q ∈ band N, ‖contribution N q (a q) (E q)‖) ≤
      (4 * (Real.pi + 1) * (Real.log 4 + 4)) * (N : ℝ) ^ (23 / 12 : ℝ) * Real.log N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let s := (N : ℝ) ^ (-(1 / 12 : ℝ))
  have hs : 0 ≤ s := Real.rpow_nonneg hx.le _
  have hK : (N : ℝ) ^ (5 / 12 : ℝ) = s * Real.sqrt N := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hscale : s * (N : ℝ) ^ 2 = (N : ℝ) ^ (23 / 12 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hx]
    norm_num
  calc
    _ ≤ ∑ q ∈ band N, (4 * s) * denominatorEnergy N q primeWeight := by
      apply sum_le_sum
      intro q hq
      have hp : q.Prime := (mem_filter.mp hq).2.1
      have : NeZero q := ⟨hp.ne_zero⟩
      have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
      apply (contribution_le N q (a q) (E q)).trans
      apply mul_le_mul_of_nonneg_right _ (denominatorEnergy_nonneg ..)
      apply (div_le_iff₀ ht).2
      calc
        _ ≤ (N : ℝ) ^ (5 / 12 : ℝ) := hE q hq
        _ = s * Real.sqrt N := hK
        _ ≤ s * (4 * (q.totient : ℝ)) := mul_le_mul_of_nonneg_left (band_totient hq) hs
        _ = _ := by ring
    _ = (4 * s) * ∑ q ∈ band N, denominatorEnergy N q primeWeight := (mul_sum ..).symm
    _ ≤ (4 * s) * ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N) :=
      mul_le_mul_of_nonneg_left (prime_total N hN) (by positivity)
    _ = (4 * (Real.pi + 1) * (Real.log 4 + 4)) * (s * (N : ℝ) ^ 2) * Real.log N := by ring
    _ = _ := by rw [hscale]

def primesBelow (N : ℕ) : Finset ℕ := (range N).filter Nat.Prime

/-- Character sum of ordered prime differences, with both logarithmic weights. -/
noncomputable def primeDifferences (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N,
    (Real.log r : ℂ) * (Real.log p : ℂ) * χ ((p : ZMod q) - (r : ZMod q))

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

theorem primeDifferences_odd (N q : ℕ) {χ : DirichletCharacter ℂ q} (hχ : χ.Odd) :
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

/-- The primitive multiplicative Fourier coefficients of the squared prime sum
are Gauss sums times character sums of prime differences. -/
theorem coefficient_eq_gauss (N q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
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

private theorem prime_primitive {q : ℕ} (hq : q.Prime) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rcases (Nat.dvd_prime hq).1 χ.conductor_dvd_level with h | h
  · exact (hχ (χ.eq_one_iff_conductor_eq_one.2 h)).elim
  · exact h

theorem coefficient_odd (N q : ℕ) (hq : q.Prime) {χ : DirichletCharacter ℂ q}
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

noncomputable def evenNonprincipal (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact univ.filter (fun χ => χ.Even ∧ χ ≠ 1)

private theorem mem_evenNonprincipal {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ evenNonprincipal q ↔ χ.Even ∧ χ ≠ 1 := by
  classical
  simp [evenNonprincipal]

private theorem split_sum {A : Type*} [AddCommMonoid A] (q : ℕ) (F : DirichletCharacter ℂ q → A)
    (hF : ∀ χ, χ.Odd → F χ = 0) :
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

theorem split_contribution (N q b : ℕ) (hq : q.Prime) :
    contribution N q b univ =
      contribution N q b {1} + contribution N q b (evenNonprincipal q) := by
  classical
  unfold contribution
  rw [split_sum q (fun χ => coefficient N q χ * star (χ (b : ZMod q)))
    (fun χ hχ => by rw [coefficient_odd N q hq hχ, zero_mul]), sum_singleton, add_div]

/-- Squared norm of the contribution from primitive characters, bounded without
reference to the numerator. -/
theorem primitive_contribution_sq (N q b : ℕ) (hq : q.Prime)
    (E : Finset (DirichletCharacter ℂ q)) (hE : ∀ χ ∈ E, χ.IsPrimitive) :
    ‖contribution N q b E‖ ^ 2 ≤ 2 * ∑ χ ∈ E, ‖primeDifferences N q χ⁻¹‖ ^ 2 := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let D := fun χ : DirichletCharacter ℂ q => ‖primeDifferences N q χ⁻¹‖
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.pos
  have hcard : (E.card : ℝ) ≤ q.totient := by
    exact_mod_cast (E.card_le_univ.trans_eq (by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]))
  have hscale : (q : ℝ) ≤ 2 * q.totient := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
    have ht : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hnum : ‖∑ χ ∈ E, coefficient N q χ * star (χ (b : ZMod q))‖ ≤
      Real.sqrt q * ∑ χ ∈ E, D χ := by
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro χ hχ
    rw [norm_mul, norm_star, coefficient_eq_gauss N q (hE χ hχ), norm_mul,
      DirichletCharacter.norm_gaussSum_stdAddChar (hE χ hχ)]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := E) (f := D)
  have hweights : 0 ≤ ∑ χ ∈ E, D χ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hfactor : (q : ℝ) * E.card ≤ 2 * (q.totient : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * (q.totient : ℝ)) * q.totient :=
        mul_le_mul hscale hcard (by positivity) (by positivity)
      _ = _ := by ring
  rw [contribution, norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hphi)).2
  calc
    _ ≤ (Real.sqrt q * ∑ χ ∈ E, D χ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnum 2
    _ = (q : ℝ) * (∑ χ ∈ E, D χ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    _ ≤ (q : ℝ) * (E.card * ∑ χ ∈ E, D χ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg q)
    _ = ((q : ℝ) * E.card) * ∑ χ ∈ E, D χ ^ 2 := by ring
    _ ≤ (2 * (q.totient : ℝ) ^ 2) * ∑ χ ∈ E, D χ ^ 2 :=
      mul_le_mul_of_nonneg_right hfactor hweights
    _ = _ := by dsimp [D]; ring

noncomputable def dispersion (N : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖primeDifferences N q χ⁻¹‖ ^ 2

theorem residual_sq (N : ℕ) (a : ℕ → ℕ) :
    (∑ q ∈ band N, ‖contribution N q (a q) (evenNonprincipal q)‖) ^ 2 ≤
      2 * Real.sqrt N * dispersion N := by
  classical
  have hc : ((band N).card : ℝ) ≤ Real.sqrt N := by
    have hn : (band N).card ≤ N.sqrt := by
      have h := card_filter_le (s := Icc 2 N.sqrt) (p := fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
      rw [Nat.card_Icc] at h
      exact h.trans (by omega)
    exact (show ((band N).card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hn).trans
      Real.nat_sqrt_le_real_sqrt
  have hsum : (∑ q ∈ band N, ‖contribution N q (a q) (evenNonprincipal q)‖ ^ 2) ≤
      2 * dispersion N := by
    unfold dispersion
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hp := (mem_filter.mp hq).2.1
    apply primitive_contribution_sq N q (a q) hp
    intro χ hχ
    exact prime_primitive hp (mem_evenNonprincipal.mp hχ).2
  calc
    _ ≤ ((band N).card : ℝ) * ∑ q ∈ band N, ‖contribution N q (a q) (evenNonprincipal q)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ Real.sqrt N * (2 * dispersion N) :=
      mul_le_mul hc hsum (sum_nonneg (fun _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem principal_sum (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) :
    (∑ q ∈ band N, ‖contribution N q (a q) {1}‖) ≤
      (4 * (Real.pi + 1) * (Real.log 4 + 4)) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hroot := Real.sqrt_pos.2 hx
  have hscale : (N : ℝ) ^ 2 / Real.sqrt N = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two (N : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
    norm_num
  calc
    _ ≤ ∑ q ∈ band N, (4 / Real.sqrt N) * denominatorEnergy N q primeWeight := by
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      have : NeZero q := ⟨hp.ne_zero⟩
      have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hp.pos
      apply (contribution_le N q (a q) {1}).trans
      apply mul_le_mul_of_nonneg_right _ (denominatorEnergy_nonneg ..)
      rw [card_singleton, Nat.cast_one]
      exact (div_le_div_iff₀ ht hroot).2 (by simpa only [one_mul] using band_totient hq)
    _ = (4 / Real.sqrt N) * ∑ q ∈ band N, denominatorEnergy N q primeWeight := (mul_sum ..).symm
    _ ≤ (4 / Real.sqrt N) * ((Real.pi + 1) * (Real.log 4 + 4) * (N : ℝ) ^ 2 * Real.log N) :=
      mul_le_mul_of_nonneg_left (prime_total N hN) (by positivity)
    _ = (4 * (Real.pi + 1) * (Real.log 4 + 4)) * ((N : ℝ) ^ 2 / Real.sqrt N) * Real.log N := by ring
    _ = _ := by rw [hscale]

/-- Finite bound for the actual prime energy with an independently chosen
reduced numerator at each prime denominator. -/
theorem energy_le_dispersion (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) (ha : reduced a) :
    energy N a primeWeight ≤
      (4 * (Real.pi + 1) * (Real.log 4 + 4)) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log N +
        Real.sqrt (2 * Real.sqrt N * dispersion N) := by
  calc
    _ ≤ ∑ q ∈ band N,
        (‖contribution N q (a q) {1}‖ + ‖contribution N q (a q) (evenNonprincipal q)‖) := by
      apply sum_le_sum
      intro q hq
      have hp := (mem_filter.mp hq).2.1
      obtain ⟨hlt, hcop⟩ := ha q hp
      have h := congrArg norm (contribution_univ N q (a q) hlt hcop)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
      rw [← h, split_contribution N q (a q) hp]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (principal_sum N hN a) (Real.le_sqrt_of_sq_le (residual_sq N a))

/-- The sufficient exponent for the dispersion of weighted prime differences. -/
theorem energy_of_dispersion_power (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℕ) (ha : reduced a)
    (δ : ℝ) (hd : dispersion N ≤ (N : ℝ) ^ (10 / 3 + 2 * δ)) :
    energy N a primeWeight ≤
      (4 * (Real.pi + 1) * (Real.log 4 + 4)) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log N +
        Real.sqrt 2 * (N : ℝ) ^ (23 / 12 + δ) := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (energy_le_dispersion N hN a ha).trans
  apply add_le_add le_rfl
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2 * Real.sqrt N * (N : ℝ) ^ (10 / 3 + 2 * δ) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (10 / 3 + 2 * δ)) := by
      rw [Real.sqrt_eq_rpow, mul_assoc]
    _ = _ := by
      rw [← Real.rpow_add hx, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast hx.le]
      congr 2
      push_cast
      ring

theorem prime_bound_of_dispersion
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, dispersion N ≤ (N : ℝ) ^ (10 / 3 + ε)) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, reduced a →
      energy N a primeWeight ≤ (N : ℝ) ^ (23 / 12 + η) := by
  intro η hη
  let δ := η / 2
  let C := 4 * (Real.pi + 1) * (Real.log 4 + 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ 1 / C * ‖(N : ℝ) ^ (5 / 12 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).bound (by positivity))
  have habsorb : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 3)
  apply Filter.eventually_atTop.mp
  filter_upwards [hD (2 * δ) (by positivity), hlog, habsorb] with N hd hl hc
  intro hN a ha
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hl
  have hClog : C * Real.log N ≤ (N : ℝ) ^ (5 / 12 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hl hC.le).trans_eq
    field_simp
  have hprincipal : C * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log N ≤ (N : ℝ) ^ (23 / 12 : ℝ) := by
    calc
      _ = (N : ℝ) ^ (3 / 2 : ℝ) * (C * Real.log N) := by ring
      _ ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (5 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_left hClog (Real.rpow_nonneg hp.le _)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hmono : (N : ℝ) ^ (23 / 12 : ℝ) ≤ (N : ℝ) ^ (23 / 12 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hpow := Real.rpow_nonneg hp.le (23 / 12 + δ)
  calc
    _ ≤ C * (N : ℝ) ^ (3 / 2 : ℝ) * Real.log N + Real.sqrt 2 * (N : ℝ) ^ (23 / 12 + δ) :=
      energy_of_dispersion_power N hN a ha δ hd
    _ ≤ (N : ℝ) ^ (23 / 12 + δ) + 2 * (N : ℝ) ^ (23 / 12 + δ) := by
      exact add_le_add (hprincipal.trans hmono) (mul_le_mul_of_nonneg_right hs hpow)
    _ = 3 * (N : ℝ) ^ (23 / 12 + δ) := by ring
    _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (23 / 12 + δ) := mul_le_mul_of_nonneg_right hc hpow
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; dsimp [δ]; ring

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

/-- The centered fourth moment over nonzero numerators measures exactly the
dispersion of the even nonprincipal character sums at a prime modulus. -/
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
  rw [split_sum q (fun χ => ‖coefficient N q χ‖ ^ 2)
    (fun χ hχ => by simp [coefficient_odd N q hq hχ]),
    coefficient_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (denominatorEnergy_nonneg ..), sum_congr rfl hnorm, ← mul_sum] at ht
  apply ht.trans
  congr 1
  apply sum_congr rfl
  intro u _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖primeAtUnit N q u‖)]
  ring

/-- Number of prime pairs at a positive directed gap, weighted by both logarithms. -/
noncomputable def gapWeight (N h : ℕ) : ℝ :=
  ∑ r ∈ (primesBelow N).filter (fun r => r + h ∈ primesBelow N),
    Real.log r * Real.log (r + h : ℕ)

noncomputable def shortSum (N H q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  charSum (fun h => (gapWeight N h : ℂ)) 1 H q χ

private theorem gapWeight_span (N h : ℕ) (hN : 2 ≤ N) :
    ‖(gapWeight N h : ℂ)‖ ≤ ((N-h : ℕ) : ℝ) * Real.log N ^ 2 := by
  let B := (primesBelow N).filter (fun r => r + h ∈ primesBelow N)
  have hlog (p : ℕ) (hp : p ∈ primesBelow N) : 0 ≤ Real.log p ∧ Real.log p ≤ Real.log N := by
    obtain ⟨hm, hprime⟩ := mem_filter.mp hp
    have hlt : p < N := mem_range.mp hm
    exact ⟨Real.log_nonneg (by exact_mod_cast hprime.one_le),
      Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hlt.le)⟩
  have h0 : 0 ≤ gapWeight N h := by
    apply sum_nonneg
    intro r hr
    exact mul_nonneg (hlog _ (mem_filter.mp hr).1).1 (hlog _ (mem_filter.mp hr).2).1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have hcard : B.card ≤ N-h := by
    calc
      _ ≤ (range (N-h)).card := by
        apply card_le_card
        intro r hr
        have ht : r+h < N := mem_range.mp (mem_filter.mp (mem_filter.mp hr).2).1
        exact mem_range.mpr (by omega)
      _ = _ := card_range _
  have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ _r ∈ B, Real.log N ^ 2 := by
      apply sum_le_sum
      intro r hr
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hr
      rw [sq]
      exact mul_le_mul (hlog _ h₁).2 (hlog _ h₂).2 (hlog _ h₂).1 hln
    _ = (B.card : ℝ) * Real.log N ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

private theorem gapWeight_norm (N h : ℕ) (hN : 2 ≤ N) :
    ‖(gapWeight N h : ℂ)‖ ≤ (N : ℝ) * Real.log N ^ 2 :=
  (gapWeight_span N h hN).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le N h) (sq_nonneg _))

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

private theorem norm_short_inv (N H q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖shortSum N H q χ⁻¹‖ = ‖shortSum N H q χ‖ := by
  have hs : star (shortSum N H q χ) = shortSum N H q χ⁻¹ := by
    unfold shortSum charSum
    rw [star_sum]
    apply sum_congr rfl
    intro h _
    rw [star_mul, MulChar.star_apply', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [← hs, norm_star]

/-- All positive prime gaps up to the cube root have dispersion at the
required power, up to four logarithms. Both orientations have equal weight. -/
theorem short_gap_dispersion (N H : ℕ) (hN : 2 ≤ N)
    (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖2 * shortSum N H q χ⁻¹‖ ^ 2) ≤
      (4 * (Real.pi + 1)) * (N : ℝ) ^ (10 / 3 : ℝ) * Real.log N ^ 4 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos : (0 : ℝ) < N := zero_lt_one.trans_le hx
  have hHN : H ≤ N := by
    have h := hH.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 3 : ℝ) ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hcoeff : (∑ h ∈ Ico 1 (1 + H), ‖(gapWeight N h : ℂ)‖ ^ 2) ≤
      (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ _h ∈ Ico 1 (1 + H), ((N : ℝ) * Real.log N ^ 2) ^ 2 :=
        sum_le_sum (fun h _ => pow_le_pow_left₀ (norm_nonneg _) (gapWeight_norm N h hN) 2)
      _ = (H : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
  have hfactor (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖2 * shortSum N H q χ⁻¹‖ ^ 2 = 4 * ‖shortSum N H q χ‖ ^ 2 := by
    rw [norm_mul, norm_short_inv]
    norm_num
    ring
  have hscale : (N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (10 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hxpos]
    norm_num
  calc
    _ = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖shortSum N H q χ‖ ^ 2 := by
      simp_rw [hfactor]
      simp_rw [mul_sum]
    _ ≤ 4 * (((Real.pi + 1) * N) * (∑ h ∈ Ico 1 (1 + H), ‖(gapWeight N h : ℂ)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (band_char_sieve N H hHN (fun h => (gapWeight N h : ℂ))) (by norm_num)
    _ ≤ 4 * (((Real.pi + 1) * N) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Real.log N ^ 2) ^ 2)) := by
      gcongr
    _ = (4 * (Real.pi + 1)) * ((N : ℝ) ^ 3 * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.log N ^ 4 := by ring
    _ = _ := by rw [hscale]

noncomputable def pairTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (r p : ℕ) : ℂ :=
  (Real.log r : ℂ) * (Real.log p : ℂ) * χ ((p : ZMod q) - (r : ZMod q))

theorem shortSum_pairs (N H q : ℕ) (χ : DirichletCharacter ℂ q) :
    shortSum N H q χ = ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N,
      if r < p ∧ p ≤ r + H then pairTerm χ r p else 0 := by
  classical
  let P := primesBelow N
  let w := fun r p : ℕ => (Real.log r : ℂ) * (Real.log p : ℂ)
  have hw (h : ℕ) : (gapWeight N h : ℂ) = ∑ r ∈ P.filter (fun r => r + h ∈ P), w r (r + h) := by
    dsimp only [gapWeight, P, w]
    push_cast
    rfl
  calc
    _ = ∑ h ∈ Ico 1 (1 + H), ∑ r ∈ P,
        if r + h ∈ P then w r (r + h) * χ (h : ZMod q) else 0 := by
      unfold shortSum charSum
      apply sum_congr rfl
      intro h _
      change (gapWeight N h : ℂ) * χ (h : ZMod q) = _
      rw [hw h, sum_mul, sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun h _ => r + h) ?_ ?_ ?_ ?_
      · intro h hh
        obtain ⟨hi, hp⟩ := mem_filter.mp hh
        obtain ⟨hl, hu⟩ := mem_Ico.mp hi
        exact mem_filter.mpr ⟨hp, by omega⟩
      · intro h _ k _ hk
        exact Nat.add_left_cancel hk
      · intro p hp
        obtain ⟨hm, hl, hu⟩ := mem_filter.mp hp
        have he : r + (p-r) = p := by omega
        have hm' : r + (p-r) ∈ P := by rw [he]; exact hm
        exact ⟨p-r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hm'⟩, he⟩
      · intro h _
        simp only [w, pairTerm, Nat.cast_add, add_sub_cancel_left]

noncomputable def farDifferences (N H q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N,
    if r + H < p ∨ p + H < r then pairTerm χ r p else 0

theorem split_prime_gaps (N H q : ℕ) (hq : q.Prime) {χ : DirichletCharacter ℂ q} (he : χ.Even) :
    primeDifferences N q χ = 2 * shortSum N H q χ + farDifferences N H q χ := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let A := fun r p : ℕ => if r < p ∧ p ≤ r + H then pairTerm χ r p else 0
  let B := fun r p : ℕ => if r + H < p ∨ p + H < r then pairTerm χ r p else 0
  have swap (r p : ℕ) : pairTerm χ p r = pairTerm χ r p := by
    unfold pairTerm
    rw [← neg_sub (p : ZMod q) (r : ZMod q), he.eval_neg]
    ring
  have hpair (r p : ℕ) : pairTerm χ r p = A r p + A p r + B r p := by
    dsimp only [A, B]
    by_cases hf : r + H < p ∨ p + H < r
    · rw [ite_eq_left hf, ite_eq_right (by omega : ¬(r < p ∧ p ≤ r + H)),
        ite_eq_right (by omega : ¬(p < r ∧ r ≤ p + H)), zero_add, zero_add]
    · rw [ite_eq_right hf, add_zero]
      rcases lt_trichotomy r p with hl | h | hl
      · simp [hl, (by omega : p ≤ r + H), hl.not_gt]
      · subst p
        simp [pairTerm, MulChar.map_nonunit χ (not_isUnit_zero : ¬IsUnit (0 : ZMod q))]
      · simp [hl, (by omega : r ≤ p + H), hl.not_gt, swap p r]
  have hswap : (∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N, A p r) =
      ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N, A r p := Finset.sum_comm
  calc
    _ = ∑ r ∈ primesBelow N, ∑ p ∈ primesBelow N, (A r p + A p r + B r p) :=
      sum_congr rfl (fun r _ => sum_congr rfl (fun p _ => hpair r p))
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [hswap, two_mul, shortSum_pairs]
      rfl

/-- The remaining dispersion only involves gaps larger than H. -/
theorem dispersion_le_far (N H : ℕ) (hN : 2 ≤ N) (hH : (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    dispersion N ≤ (8 * (Real.pi + 1)) * (N : ℝ) ^ (10 / 3 : ℝ) * Real.log N ^ 4 +
      2 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖farDifferences N H q χ⁻¹‖ ^ 2 := by
  classical
  have hsplit : dispersion N ≤
      2 * (∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖2 * shortSum N H q χ⁻¹‖ ^ 2) +
      2 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖farDifferences N H q χ⁻¹‖ ^ 2 := by
    unfold dispersion
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro χ hχ
    have hinv : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
    rw [split_prime_gaps N H q (mem_filter.mp hq).2.1 hinv]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖2 * shortSum N H q χ⁻¹‖ - ‖farDifferences N H q χ⁻¹‖)]
  apply hsplit.trans
  apply add_le_add _ le_rfl
  linarith only [short_gap_dispersion N H hN hH]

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
            ∑ m ∈ range (N-q), f ((q + m : ℕ) : ZMod q) := by
          conv_lhs => rw [show N = q + (N-q) by omega]
          rw [sum_range_add]
        _ = ∑ m ∈ range (N-q), f (m : ZMod q) := by simp [hq]
        _ = _ := by
          have hm : Nat.mod (N-q) q = Nat.mod N q := (Nat.mod_eq_sub_mod hle).symm
          rw [ih (N-q) hk, hm]

/-- Integer pairs in a complete residue block give the constant-density
model for prime differences. The common step also allows the odd-integer model. -/
noncomputable def intervalModel (M d q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ range M, ∑ p ∈ range M, χ ((d : ZMod q) * ((p : ZMod q) - (r : ZMod q)))

theorem interval_model_bound (M d q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    ‖intervalModel M d q χ‖ ≤ (q : ℝ) ^ 2 := by
  let K := Nat.mod M q
  have hsum : (∑ x, χ x) = 0 := MulChar.sum_eq_zero_of_ne_one hn
  have hright (b : ZMod q) : (∑ x, χ (x-b)) = 0 := by
    apply Eq.trans _ hsum
    exact Fintype.sum_equiv (Equiv.subRight b) _ _ (fun _ => rfl)
  have hleft (b : ZMod q) : (∑ x, χ (b-x)) = 0 := by
    apply Eq.trans _ hsum
    exact Fintype.sum_equiv (Equiv.subLeft b) _ _ (fun _ => rfl)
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

theorem interval_model_dispersion (N M d : ℕ) :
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
          _ = q.totient := by rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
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

private theorem mangoldt_vaughan_bridge (N : ℕ) (t : ℝ) :
    expSum (N+1) mangoldt t = OAI.Problem337.Vaughan.weightedSum
      (Ioc 0 N) (fun k => OAI.Problem337.VaughanBilinear.phase (t * k))
      ArithmeticFunction.vonMangoldt := by
  unfold expSum mangoldt OAI.Problem337.Vaughan.weightedSum OAI.Problem337.VaughanBilinear.phase
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add, Real.fourierChar_apply]
  apply sum_congr rfl
  intro k _
  rw [mul_comm t (k : ℝ), ← mul_assoc]

private theorem prime_point_error (N : ℕ) (hN : 2 ≤ N) (t : ℝ) :
    ‖expSum N primeWeight t‖ ≤ ‖expSum (N+1) mangoldt t‖ + (2 * Real.sqrt N + 1) * Real.log N := by
  let z := fun k : ℕ => Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hz (k : ℕ) : ‖z k‖ = 1 := by simp [z, Complex.norm_exp]
  have hpow : ‖expSum N higherPowerWeight t‖ ≤ 2 * Real.sqrt N * Real.log N := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (higherPower_mass N hN)
    apply sum_le_sum
    intro k _
    change ‖higherPowerWeight k * z k‖ ≤ _
    rw [norm_mul, hz, mul_one]
    by_cases hk : k.Prime
    · simp [higherPowerWeight, hk]
    · simp only [higherPowerWeight, hk, ite_false, mangoldt, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_refl]
  have hlast : ‖mangoldt N * z N‖ ≤ Real.log N := by
    rw [norm_mul, hz, mul_one, mangoldt, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  have hsplit : expSum N primeWeight t + expSum N higherPowerWeight t + mangoldt N * z N =
      expSum (N+1) mangoldt t := by
    unfold expSum
    rw [sum_range_succ, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    by_cases hk : k.Prime <;> simp [primeWeight, higherPowerWeight, hk]
  have hrepr : expSum N primeWeight t =
      expSum (N+1) mangoldt t - mangoldt N * z N - expSum N higherPowerWeight t := by
    rw [← hsplit]
    abel
  calc
    _ ≤ ‖expSum (N+1) mangoldt t - mangoldt N * z N‖ + ‖expSum N higherPowerWeight t‖ := by
      conv_lhs => rw [hrepr]
      exact norm_sub_le _ _
    _ ≤ (‖expSum (N+1) mangoldt t‖ + ‖mangoldt N * z N‖) + ‖expSum N higherPowerWeight t‖ := by
      exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith only [hpow, hlast]

private theorem band_envelope {N q : ℕ} (hN : 2 ≤ N) (hq : q ∈ band N) :
    OAI.Problem337.Vaughan.approximationEnvelope N q ≤ 4 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hp := (mem_filter.mp hq).2.1
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos := zero_lt_one.trans_le hx
  have hqr : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hu : (q : ℝ) ≤ Real.sqrt N :=
    (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2).trans
      Real.nat_sqrt_le_real_sqrt
  have hn : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hq).2.2
  have hroot : Real.sqrt N ≤ 2 * q :=
    (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith only [hn]⟩
  have hquarter : (N : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [← Real.rpow_mul_natCast hxpos.le, mul_pow, Real.sq_sqrt hqr.le]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hdiv : (N : ℝ) / Real.sqrt q ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hqr)).2
    have hprod : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = N := by
      rw [← Real.rpow_add hxpos]
      norm_num
    calc
      _ = _ := hprod.symm
      _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (2 * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ = _ := by ring
  have hmul : Real.sqrt ((N : ℝ) * q) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      _ ≤ (N : ℝ) * Real.sqrt N := mul_le_mul_of_nonneg_left hu hxpos.le
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, ← Real.rpow_mul_natCast hxpos.le]
        norm_num
  have hmono := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5)
  unfold OAI.Problem337.Vaughan.approximationEnvelope
  linarith only [hdiv, hmul, hmono]

theorem band_prime_point_bound :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q ∈ band N, ∀ u : (ZMod q)ˣ,
      ‖primeAtUnit N q u‖ ≤ 65000 * Real.log N ^ 4 * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hlogs : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound,
    hlogs, Filter.eventually_ge_atTop (2 : ℕ)] with N hv hlog hN
  intro q hq u
  have hp := (mem_filter.mp hq).2.1
  have : NeZero q := ⟨hp.ne_zero⟩
  let b := u.val.val
  let t := (b : ℝ) / q
  have hb : b.Coprime q := (ZMod.isUnit_iff_coprime b q).mp (by
    dsimp only [b]
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit)
  have hqN : q ≤ N := (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.sqrt_le_self _)
  have hθ : |t - ((b : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simp [t]
  have hm := hv t (b : ℤ) q hp.pos hb.isCoprime hθ hqN
  rw [← mangoldt_vaughan_bridge N t] at hm
  let P := (N : ℝ) ^ (4 / 5 : ℝ)
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP : 1 ≤ P := Real.one_le_rpow hx (by norm_num)
  have hs : Real.sqrt N ≤ P := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hL : Real.log (N : ℝ) ≤ Real.log N ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlog (by decide : 1 ≤ 4)
  have he := mul_le_mul_of_nonneg_left (band_envelope hN hq)
    (show 0 ≤ 16200 * Real.log (N : ℝ) ^ 4 by positivity)
  have he' : (2 * Real.sqrt N + 1) * Real.log N ≤ (3 * P) * Real.log N ^ 4 :=
    mul_le_mul (by linarith) hL (by linarith) (by positivity)
  change ‖expSum N primeWeight t‖ ≤ 65000 * Real.log N ^ 4 * P
  have hprime := prime_point_error N hN t
  change _ ≤ 16200 * Real.log N ^ 4 * (4 * P) at he
  nlinarith only [hprime, hm, he, he', mul_nonneg (by positivity : 0 ≤ Real.log (N : ℝ) ^ 4) (zero_le_one.trans hP)]

private theorem dispersion_le_sup (N : ℕ) (U : ℝ)
    (hU : ∀ q ∈ band N, ∀ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ≤ U) :
    dispersion N ≤ U ^ 2 * ∑ q ∈ band N, denominatorEnergy N q primeWeight := by
  rw [dispersion, mul_sum]
  apply sum_le_sum
  intro q hq
  have hp := (mem_filter.mp hq).2.1
  have : NeZero q := ⟨hp.ne_zero⟩
  have hsum : (∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 2) = denominatorEnergy N q primeWeight :=
    sum_units_val q (fun b => ‖expSum N primeWeight ((b : ℝ) / q)‖ ^ 2)
  have h4 : (∑ u : (ZMod q)ˣ, ‖primeAtUnit N q u‖ ^ 4) ≤ U ^ 2 * denominatorEnergy N q primeWeight := by
    rw [← hsum, mul_sum]
    apply sum_le_sum
    intro u _
    calc
      _ = ‖primeAtUnit N q u‖ ^ 2 * ‖primeAtUnit N q u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hU q hq u) 2) (sq_nonneg _)
  have hphi : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by exact_mod_cast hp.pos)
  exact (le_add_of_nonneg_left (sq_nonneg (denominatorEnergy N q primeWeight))).trans
    ((fourth_moment_identity N q hp).le.trans
      (mul_le_mul hphi h4 (sum_nonneg (fun u _ => by positivity)) (Nat.cast_nonneg q)))

noncomputable def farDispersion (N H : ℕ) : ℝ :=
  ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖farDifferences N H q χ⁻¹‖ ^ 2

private theorem far_le_dispersion (N H : ℕ) :
    farDispersion N H ≤ 2 * dispersion N +
      2 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖2 * shortSum N H q χ⁻¹‖ ^ 2 := by
  classical
  unfold farDispersion dispersion
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro χ hχ
  have hinv : χ⁻¹.Even := by
    change χ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
  have hs := split_prime_gaps N H q (mem_filter.mp hq).2.1 hinv
  have he : farDifferences N H q χ⁻¹ = primeDifferences N q χ⁻¹ - 2 * shortSum N H q χ⁻¹ := by
    rw [hs]
    abel
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖primeDifferences N q χ⁻¹‖ - ‖2 * shortSum N H q χ⁻¹‖)]

/-- A bound for the full long-gap sum with the actual prime weights. -/
theorem far_dispersion_vaughan :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ H : ℕ,
      (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) →
      farDispersion N H ≤ C * (N : ℝ) ^ (18 / 5 : ℝ) * Real.log N ^ 9 := by
  let A := (Real.pi + 1) * (Real.log 4 + 4)
  let B := 4 * (Real.pi + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * 65000 ^ 2 * A + 2 * B, by positivity, ?_⟩
  have hlogs : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [band_prime_point_bound, hlogs, Filter.eventually_ge_atTop (2 : ℕ)] with N hp hl hN
  intro H hH
  let U := 65000 * Real.log N ^ 4 * (N : ℝ) ^ (4 / 5 : ℝ)
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos := zero_lt_one.trans_le hx
  have hcombine : ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 * (N : ℝ) ^ 2 = (N : ℝ) ^ (18 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_two (N : ℝ), ← Real.rpow_add hxpos]
    norm_num
  have hd : dispersion N ≤ 65000 ^ 2 * A * (N : ℝ) ^ (18 / 5 : ℝ) * Real.log N ^ 9 := by
    calc
      _ ≤ U ^ 2 * ∑ q ∈ band N, denominatorEnergy N q primeWeight := dispersion_le_sup N U hp
      _ ≤ U ^ 2 * (A * (N : ℝ) ^ 2 * Real.log N) :=
        mul_le_mul_of_nonneg_left (prime_total N hN) (sq_nonneg _)
      _ = _ := by dsimp only [U]; rw [← hcombine]; ring
  have hmono : (N : ℝ) ^ (10 / 3 : ℝ) ≤ (N : ℝ) ^ (18 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hlogmono : Real.log (N : ℝ) ^ 4 ≤ Real.log N ^ 9 :=
    pow_le_pow_right₀ hl (by decide : 4 ≤ 9)
  have hsmall := (short_gap_dispersion N H hN hH).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hmono hB.le) hlogmono (by positivity) (by positivity))
  linarith only [far_le_dispersion N H, hd, hsmall]

private noncomputable def tailWeight (N H h : ℕ) : ℝ :=
  if H < h then gapWeight N h else 0

private theorem far_eq_charSum (N H q : ℕ) (hH : H ≤ N) (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (he : χ.Even) :
    farDifferences N H q χ = 2 * charSum (fun h => (tailWeight N H h : ℂ)) 1 N q χ := by
  classical
  have hz : farDifferences N N q χ = 0 := by
    unfold farDifferences
    apply sum_eq_zero
    intro r hr
    apply sum_eq_zero
    intro p hp
    have hrN : r < N := mem_range.mp (mem_filter.mp hr).1
    have hpN : p < N := mem_range.mp (mem_filter.mp hp).1
    exact ite_eq_right (by omega)
  have hfull := split_prime_gaps N N q hq he
  rw [hz, add_zero] at hfull
  have hboth := split_prime_gaps N H q hq he
  rw [hfull] at hboth
  let F := fun h : ℕ => (gapWeight N h : ℂ) * χ (h : ZMod q)
  have hset : (Ico 1 (1+N)).filter (fun h => h ≤ H) = Ico 1 (1+H) := by
    ext h
    simp only [mem_filter, mem_Ico]
    omega
  have hpre : (∑ h ∈ Ico 1 (1+N), if h ≤ H then F h else 0) = shortSum N H q χ := by
    rw [← sum_filter, hset]
    rfl
  have hpart : shortSum N N q χ =
      shortSum N H q χ + charSum (fun h => (tailWeight N H h : ℂ)) 1 N q χ := by
    rw [← hpre, charSum, ← sum_add_distrib]
    unfold shortSum charSum
    apply sum_congr rfl
    intro h _
    by_cases hh : h ≤ H <;> simp [F, tailWeight, hh, show (H < h) ↔ ¬ h ≤ H by omega]
  rw [hpart, mul_add] at hboth
  exact (add_left_cancel hboth).symm

private theorem real_char_norm_inv (c : ℕ → ℝ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖charSum (fun h => (c h : ℂ)) 1 N q χ⁻¹‖ = ‖charSum (fun h => (c h : ℂ)) 1 N q χ‖ := by
  have he : star (charSum (fun h => (c h : ℂ)) 1 N q χ) = charSum (fun h => (c h : ℂ)) 1 N q χ⁻¹ := by
    unfold charSum
    rw [star_sum]
    apply sum_congr rfl
    intro h _
    rw [star_mul, MulChar.star_apply', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [← he, norm_star]

private theorem gap_tail_square_mass (N H : ℕ) (hN : 2 ≤ N) :
    (∑ h ∈ Ico 1 (1+N), ‖(tailWeight N H h : ℂ)‖ ^ 2) ≤
      ((N-H : ℕ) : ℝ) ^ 3 * Real.log N ^ 4 := by
  have hset : (Ico 1 (1+N)).filter (fun h => H < h) = Ico (1+H) (1+N) := by
    ext h
    simp only [mem_filter, mem_Ico]
    omega
  calc
    _ = ∑ h ∈ (Ico 1 (1+N)).filter (fun h => H < h), ‖(gapWeight N h : ℂ)‖ ^ 2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases hh : H < h <;> simp [tailWeight, hh]
    _ ≤ ∑ _h ∈ Ico (1+H) (1+N), (((N-H : ℕ) : ℝ) * Real.log N ^ 2) ^ 2 := by
      rw [hset]
      apply sum_le_sum
      intro h hh
      have hl := (mem_Ico.mp hh).1
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (gapWeight_span N h hN).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show N-h ≤ N-H by omega)) (sq_nonneg _))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_add_left]
      ring

theorem terminal_gap_bound (N H : ℕ) (hN : 2 ≤ N) (hH : H ≤ N) :
    farDispersion N H ≤ (4 * (Real.pi + 1)) * N * ((N-H : ℕ) : ℝ) ^ 3 * Real.log N ^ 4 := by
  classical
  let c := fun h : ℕ => (tailWeight N H h : ℂ)
  have heq : farDispersion N H = 4 * ∑ q ∈ band N, ∑ χ ∈ evenNonprincipal q, ‖charSum c 1 N q χ‖ ^ 2 := by
    unfold farDispersion
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro χ hχ
    have he : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from (mem_evenNonprincipal.mp hχ).1, inv_one]
    rw [far_eq_charSum N H q hH (mem_filter.mp hq).2.1 he, norm_mul, real_char_norm_inv]
    dsimp only [c]
    norm_num
    ring
  rw [heq]
  have hs := (band_char_sieve N N le_rfl c).trans
    (mul_le_mul_of_nonneg_left (gap_tail_square_mass N H hN) (by positivity))
  linarith only [hs]

/-- The target exponent for every pair within N^(7/9) of the largest possible gap. -/
theorem terminal_gap_target (N H : ℕ) (hN : 2 ≤ N) (hH : H ≤ N)
    (hL : ((N-H : ℕ) : ℝ) ≤ (N : ℝ) ^ (7 / 9 : ℝ)) :
    farDispersion N H ≤ (4 * (Real.pi + 1)) * (N : ℝ) ^ (10 / 3 : ℝ) * Real.log N ^ 4 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hscale : (N : ℝ) * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3 = (N : ℝ) ^ (10 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    norm_num
  calc
    _ ≤ _ := terminal_gap_bound N H hN hH
    _ ≤ (4 * (Real.pi + 1)) * N * ((N : ℝ) ^ (7 / 9 : ℝ)) ^ 3 * Real.log N ^ 4 := by gcongr
    _ = _ := by rw [← hscale]; ring

/-- Logarithmic mass of the two signed long differences in a residue class. -/
noncomputable def longClassMass (N H q : ℕ) (x : ZMod q) : ℝ := by
  classical
  exact ∑ h ∈ Ico 1 (1+N),
    ((if (h : ZMod q) = x then tailWeight N H h else 0) +
     (if -(h : ZMod q) = x then tailWeight N H h else 0))

noncomputable def longClassMean (N H q : ℕ) : ℝ :=
  (∑ u : (ZMod q)ˣ, longClassMass N H q u) / q.totient

noncomputable def longClassVariance (N H q : ℕ) : ℝ :=
  ∑ u : (ZMod q)ˣ, (longClassMass N H q u - longClassMean N H q) ^ 2

private theorem mass_transform (N H q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    unitCharSum (fun u => (longClassMass N H q u : ℂ)) χ =
      ∑ h ∈ Ico 1 (1+N), (tailWeight N H h : ℂ) * (χ (h : ZMod q) + χ (-(h : ZMod q))) := by
  classical
  have hm (x : ZMod q) : (longClassMass N H q x : ℂ) = ∑ h ∈ Ico 1 (1+N),
      ((if (h : ZMod q) = x then (tailWeight N H h : ℂ) else 0) +
       (if -(h : ZMod q) = x then (tailWeight N H h : ℂ) else 0)) := by
    unfold longClassMass
    push_cast
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp
  calc
    _ = ∑ x : ZMod q, χ x * (longClassMass N H q x : ℂ) := by
      rw [← sum_units_eq_sum_residues χ (fun x => (longClassMass N H q x : ℂ))]
      exact sum_congr rfl (fun u _ => mul_comm _ _)
    _ = _ := by
      simp_rw [hm, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, Finset.sum_ite_eq, mem_univ,
        ite_true]
      ring

private theorem centered_transform (N H q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) :
    unitCharSum (fun u => ((longClassMass N H q u - longClassMean N H q : ℝ) : ℂ)) χ =
    unitCharSum (fun u => (longClassMass N H q u : ℂ)) χ := by
  have hsum : (∑ u : (ZMod q)ˣ, χ (u : ZMod q)) = 0 := by
    simpa using (sum_units_eq_sum_residues χ (fun _ => 1)).trans
      (by simpa using (MulChar.sum_eq_zero_of_ne_one hn))
  unfold unitCharSum
  simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_zero, sub_zero]

private theorem centered_principal (N H q : ℕ) [NeZero q] :
    unitCharSum (fun u => ((longClassMass N H q u - longClassMean N H q : ℝ) : ℂ))
      (1 : DirichletCharacter ℂ q) = 0 := by
  have ht : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hr : (∑ u : (ZMod q)ˣ, (longClassMass N H q u - longClassMean N H q)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
      longClassMean, mul_div_cancel₀ _ ht, sub_self]
  unfold unitCharSum
  calc
    _ = ∑ u : (ZMod q)ˣ, ((longClassMass N H q u - longClassMean N H q : ℝ) : ℂ) := by
      apply sum_congr rfl
      intro u _
      rw [MulChar.one_apply u.isUnit, mul_one]
    _ = _ := by exact_mod_cast hr

/-- Exact variance of the long prime-pair counts on the nonzero residue classes. -/
theorem far_class_identity (N H q : ℕ) (hH : H ≤ N) (hq : q.Prime) :
    (∑ χ ∈ evenNonprincipal q, ‖farDifferences N H q χ⁻¹‖ ^ 2) =
      (q.totient : ℝ) * longClassVariance N H q := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let f := fun u : (ZMod q)ˣ => ((longClassMass N H q u - longClassMean N H q : ℝ) : ℂ)
  have hnon (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
      unitCharSum f χ = ∑ h ∈ Ico 1 (1+N), (tailWeight N H h : ℂ) *
        (χ (h : ZMod q) + χ (-(h : ZMod q))) :=
    (centered_transform N H q hn).trans (mass_transform N H q χ)
  have htotal := charParseval_normSq (n := q) f
  have hvanish (χ : DirichletCharacter ℂ q) (ho : χ.Odd) : ‖unitCharSum f χ‖ ^ 2 = 0 := by
    have hn : χ ≠ 1 := by
      rintro rfl
      exact DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ q) ⟨DirichletCharacter.even_one, ho⟩
    rw [hnon χ hn]
    simp [ho.eval_neg]
  rw [split_sum q (fun χ => ‖unitCharSum f χ‖ ^ 2) hvanish,
    show unitCharSum f 1 = 0 from centered_principal N H q] at htotal
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at htotal
  calc
    _ = ∑ χ ∈ evenNonprincipal q, ‖unitCharSum f χ‖ ^ 2 := by
      apply sum_congr rfl
      intro χ hχ
      obtain ⟨he, hn⟩ := mem_evenNonprincipal.mp hχ
      have hi : χ⁻¹.Even := by
        change χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from he, inv_one]
      have heq : unitCharSum f χ = 2 * charSum (fun h => (tailWeight N H h : ℂ)) 1 N q χ := by
        rw [hnon χ hn, charSum, mul_sum]
        apply sum_congr rfl
        intro h _
        rw [he.eval_neg]
        ring
      rw [heq, far_eq_charSum N H q hH hq hi, norm_mul, norm_mul, real_char_norm_inv]
    _ = _ := htotal.trans (by
      congr 1
      apply sum_congr rfl
      intro u _
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

theorem far_variance_comparison (N H : ℕ) (hH : H ≤ N) :
    (Real.sqrt N / 4) * (∑ q ∈ band N, longClassVariance N H q) ≤ farDispersion N H ∧
    farDispersion N H ≤ Real.sqrt N * ∑ q ∈ band N, longClassVariance N H q := by
  have heq : farDispersion N H = ∑ q ∈ band N, (q.totient : ℝ) * longClassVariance N H q :=
    sum_congr rfl (fun q hq => far_class_identity N H q hH (mem_filter.mp hq).2.1)
  have hv (q : ℕ) : 0 ≤ longClassVariance N H q := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [heq, mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_right (by linarith only [band_totient hq]) (hv q)
  · apply sum_le_sum
    intro q hq
    apply mul_le_mul_of_nonneg_right _ (hv q)
    apply le_trans _ (Real.nat_sqrt_le_real_sqrt (a := N))
    exact_mod_cast (Nat.totient_le q).trans (mem_Icc.mp (mem_filter.mp hq).1).2

end PrimeDifferences

end GoldbachWorstNumerator
