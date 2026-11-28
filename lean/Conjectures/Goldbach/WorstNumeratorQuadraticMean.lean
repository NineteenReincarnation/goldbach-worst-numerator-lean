import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve

/-!
For one chosen reduced fraction per prime denominator, the additive large sieve
gives the desired estimate for η greater than 1/12. For the remaining exponents
we bound the contribution of higher prime powers and count the numerators
at which a large share of a modulus's Fourier energy can concentrate.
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

end GoldbachWorstNumerator
