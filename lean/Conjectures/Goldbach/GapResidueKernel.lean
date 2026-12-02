import Mathlib

/-!
For a finite sequence of real gap weights, the centered variance on unit
residue classes has a diagonal term, two ordered collision sums, and a
subtractive term for the mean. Matching a model to the total gap mass
makes the subtractive term depend only on the nonunit gaps.
-/

namespace GoldbachGapResidue

open Finset

noncomputable local instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _

/-- Combine the two signed representatives of each positive gap. -/
noncomputable def signedClassMass (N q : ℕ) (w : ℕ → ℝ) (x : ZMod q) : ℝ := by
  classical
  exact ∑ h ∈ Ico 1 (1+N),
    ((if (h : ZMod q) = x then w h else 0) +
     (if -(h : ZMod q) = x then w h else 0))

noncomputable def signedClassMean (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ u : (ZMod q)ˣ, signedClassMass N q w u) / q.totient

noncomputable def centeredClassMass (N q : ℕ) (w : ℕ → ℝ) (u : (ZMod q)ˣ) : ℝ :=
  signedClassMass N q w u - signedClassMean N q w

noncomputable def signedClassVariance (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ u : (ZMod q)ˣ, (centeredClassMass N q w u) ^ 2

private theorem signedClassMass_sub (N q : ℕ) (a b : ℕ → ℝ) (x : ZMod q) :
    signedClassMass N q (fun h => a h - b h) x =
      signedClassMass N q a x - signedClassMass N q b x := by
  classical
  unfold signedClassMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  split_ifs <;> ring

theorem centeredClassMass_sub (N q : ℕ) (a b : ℕ → ℝ) (u : (ZMod q)ˣ) :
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

/-- A positive gap contributes both of its signs to the residue-class count. -/
private noncomputable def signedGapIndicator (q h : ℕ) (u : (ZMod q)ˣ) : ℝ := by
  classical
  exact (if (h : ZMod q) = (u : ZMod q) then 1 else 0) +
    (if -(h : ZMod q) = (u : ZMod q) then 1 else 0)

private noncomputable def gapMultiplicity (q h : ℕ) : ℝ := by
  classical
  exact if IsUnit (h : ZMod q) then 2 else 0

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
    have hn : a ≠ (u : ZMod q) := by
      intro he
      exact ha (he ▸ u.isUnit)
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

private noncomputable def gapCollision (q h k : ℕ) : ℝ := by
  classical
  exact if IsUnit (h : ZMod q) then
    (if (h : ZMod q) = (k : ZMod q) then 2 else 0) +
    (if (h : ZMod q) = -(k : ZMod q) then 2 else 0)
    else 0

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

/-- The two congruence tests contribute with a subtraction for the mean over units. -/
noncomputable def centeredGapKernel (q h k : ℕ) : ℝ :=
  gapCollision q h k - gapMultiplicity q h * gapMultiplicity q k / q.totient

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

private theorem centered_kernel_eq (q h k : ℕ) [NeZero q] :
    (∑ u : (ZMod q)ˣ,
      (signedGapIndicator q h u - gapMultiplicity q h / q.totient) *
      (signedGapIndicator q k u - gapMultiplicity q k / q.totient)) =
      centeredGapKernel q h k := by
  simpa only [sum_signedGapIndicator, sum_signedGapIndicator_mul, centeredGapKernel]
    using sum_centered_product q (signedGapIndicator q h) (signedGapIndicator q k)

private theorem centered_mass_eq_sum (N q : ℕ) (w : ℕ → ℝ) (u : (ZMod q)ˣ) :
    centeredClassMass N q w u =
      ∑ h ∈ Ico 1 (1+N), w h * (signedGapIndicator q h u - gapMultiplicity q h / q.totient) := by
  classical
  have hm (x : (ZMod q)ˣ) :
      signedClassMass N q w x = ∑ h ∈ Ico 1 (1+N), w h * signedGapIndicator q h x := by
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

/-- Exact expansion in ordered pairs of positive gaps. The kernel retains the
centered contribution for both congruence signs. -/
theorem signed_variance_gap_kernel (N q : ℕ) [NeZero q] (w : ℕ → ℝ) :
    signedClassVariance N q w =
      ∑ h ∈ Ico 1 (1+N), ∑ k ∈ Ico 1 (1+N), w h * w k * centeredGapKernel q h k := by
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
          (signedGapIndicator q k u - gapMultiplicity q k / q.totient)) := by
      apply sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [← mul_sum, centered_kernel_eq]

noncomputable def diagonalGapVariance (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h ∈ Ico 1 (1+N), (w h)^2 * centeredGapKernel q h h

noncomputable def offDiagonalGapVariance (N q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h ∈ Ico 1 (1+N), ∑ k ∈ (Ico 1 (1+N)).erase h,
    w h * w k * centeredGapKernel q h k

theorem signed_variance_diagonal_split (N q : ℕ) [NeZero q] (w : ℕ → ℝ) :
    signedClassVariance N q w = diagonalGapVariance N q w + offDiagonalGapVariance N q w := by
  rw [signed_variance_gap_kernel, diagonalGapVariance, offDiagonalGapVariance, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  have he := sum_erase_add (Ico 1 (1+N))
    (fun k => w h * w k * centeredGapKernel q h k) hh
  simpa only [add_comm, sq] using he.symm

/-- The diagonal excludes differences divisible by q. Since q is odd, the two
signs of a unit gap are distinct. -/
theorem centered_gap_diagonal_prime (q h : ℕ) (hp : q.Prime) (hq : 2 < q) :
    centeredGapKernel q h h =
      if IsUnit (h : ZMod q) then 2 - 4 / (q.totient : ℝ) else 0 := by
  classical
  have : Fact q.Prime := ⟨hp⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    simp only [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num,
      ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hh
    omega
  by_cases hu : IsUnit (h : ZMod q)
  · have ha : (h : ZMod q) ≠ -(h : ZMod q) := by
      intro he
      have hm : (2 : ZMod q) * (h : ZMod q) = 0 := by
        rw [two_mul]
        calc
          _ = (h : ZMod q) + (-(h : ZMod q)) := congrArg ((h : ZMod q) + ·) he
          _ = _ := add_neg_cancel _
      exact (mul_eq_zero.mp hm).elim h2 hu.ne_zero
    simp only [centeredGapKernel, gapCollision, gapMultiplicity, hu, ite_true, ha, ite_false]
    norm_num
  · simp only [centeredGapKernel, gapCollision, gapMultiplicity, hu, ite_false, zero_mul, zero_div, sub_self]

/-- A collision of distinct unit gaps has positive kernel when the odd prime
modulus is greater than three. Cancellation must use the weights across pairs. -/
theorem centered_gap_kernel_pos_of_congruent (q h k : ℕ) (hp : q.Prime) (hq : 3 < q)
    (hu : IsUnit (h : ZMod q)) (he : (h : ZMod q) = (k : ZMod q)) :
    0 < centeredGapKernel q h k := by
  classical
  have hk : IsUnit (k : ZMod q) := he ▸ hu
  have ht : (2 : ℝ) < q.totient := by
    rw [Nat.totient_prime hp]
    exact_mod_cast (show 2 < q - 1 by omega)
  have hdiv : 4 / (q.totient : ℝ) < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  unfold centeredGapKernel gapCollision gapMultiplicity
  simp only [hk, he, ite_true]
  split_ifs <;> nlinarith

/-- The zero-total normalization moves the subtractive term to the gaps outside
the unit classes, without taking absolute values of the collision weights. -/
theorem signed_variance_zero_total (N q : ℕ) [NeZero q] (w : ℕ → ℝ)
    (hw : (∑ h ∈ Ico 1 (1+N), w h) = 0) :
    signedClassVariance N q w =
      (∑ h ∈ Ico 1 (1+N), ∑ k ∈ Ico 1 (1+N), w h * w k * gapCollision q h k) -
        4 * (∑ h ∈ (Ico 1 (1+N)).filter (fun h : ℕ => ¬ IsUnit (h : ZMod q)), w h)^2 /
          q.totient := by
  classical
  let S := Ico 1 (1+N)
  let M := ∑ h ∈ S.filter (fun h : ℕ => ¬ IsUnit (h : ZMod q)), w h
  have hm : (∑ h ∈ S, w h * gapMultiplicity q h) = -2 * M := by
    have hsplit := sum_filter_add_sum_filter_not (s := S) (p := fun h => IsUnit (h : ZMod q)) (f := w)
    change (∑ h ∈ S, w h) = 0 at hw
    rw [hw] at hsplit
    have he : (∑ h ∈ S, w h * gapMultiplicity q h) =
        2 * ∑ h ∈ S.filter (fun h : ℕ => IsUnit (h : ZMod q)), w h := by
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro h _
      by_cases hh : IsUnit (h : ZMod q) <;> simp [gapMultiplicity, hh, mul_comm]
    rw [he]
    dsimp only [M]
    linarith
  rw [signed_variance_gap_kernel]
  change (∑ h ∈ S, ∑ k ∈ S, w h * w k * centeredGapKernel q h k) = _
  have hterm (h k : ℕ) :
      w h * w k * centeredGapKernel q h k =
        w h * w k * gapCollision q h k -
        ((w h * gapMultiplicity q h) * (w k * gapMultiplicity q k)) / q.totient := by
    unfold centeredGapKernel
    ring
  have hrank :
      (∑ h ∈ S, ∑ k ∈ S, ((w h * gapMultiplicity q h) * (w k * gapMultiplicity q k)) / q.totient) =
        (∑ h ∈ S, w h * gapMultiplicity q h)^2 / q.totient := by
    rw [sq, sum_mul_sum]
    simp_rw [sum_div]
  simp_rw [hterm, sum_sub_distrib]
  rw [hrank, hm]
  change _ = (∑ h ∈ S, ∑ k ∈ S, w h * w k * gapCollision q h k) - 4 * M^2 / q.totient
  ring

/-- Rescale the deterministic model to match the total mass on the selected gaps. -/
noncomputable def gapMassScale (N : ℕ) (actual model : ℕ → ℝ) : ℝ :=
  (∑ h ∈ Ico 1 (1+N), actual h) / (∑ h ∈ Ico 1 (1+N), model h)

noncomputable def normalizedGapResidual (N : ℕ) (actual model : ℕ → ℝ) (h : ℕ) : ℝ :=
  actual h - gapMassScale N actual model * model h

theorem normalized_gap_zero_total (N : ℕ) (actual model : ℕ → ℝ)
    (hm : (∑ h ∈ Ico 1 (1+N), model h) ≠ 0) :
    (∑ h ∈ Ico 1 (1+N), normalizedGapResidual N actual model h) = 0 := by
  unfold normalizedGapResidual gapMassScale
  rw [sum_sub_distrib, ← mul_sum, div_mul_cancel₀ _ hm, sub_self]

theorem signed_class_variance_smul (N q : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    signedClassVariance N q (fun h => c * w h) = c^2 * signedClassVariance N q w := by
  have he (u : (ZMod q)ˣ) :
      centeredClassMass N q (fun h => c * w h) u = c * centeredClassMass N q w u := by
    rw [centered_mass_eq_sum, centered_mass_eq_sum, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  simp only [signedClassVariance, he, mul_pow, mul_sum]

/-- Ordered off-diagonal collisions, with sign 1 for congruence and -1 for
opposite congruence. -/
noncomputable def gapCongruenceCross (N q : ℕ) (sign : ZMod q) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ Ico 1 (1+N), ∑ k ∈ (Ico 1 (1+N)).erase h,
    if IsUnit (h : ZMod q) ∧ (h : ZMod q) = sign * (k : ZMod q)
      then 2 * w h * w k else 0

noncomputable def gapUnitSquareMass (N q : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ (Ico 1 (1+N)).filter (fun h : ℕ => IsUnit (h : ZMod q)), (w h)^2

noncomputable def gapNonunitMass (N q : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ h ∈ (Ico 1 (1+N)).filter (fun h : ℕ => ¬ IsUnit (h : ZMod q)), w h

/-- A signed formula for the separate collision sums after the deterministic
model is matched to the total mass. The centering contribution remains subtractive. -/
theorem zero_total_prime_cross_terms (N q : ℕ) (hp : q.Prime) (hq : 2 < q)
    (w : ℕ → ℝ) (hw : (∑ h ∈ Ico 1 (1+N), w h) = 0) :
    signedClassVariance N q w =
      2 * gapUnitSquareMass N q w + gapCongruenceCross N q 1 w +
        gapCongruenceCross N q (-1) w - 4 * (gapNonunitMass N q w)^2 / q.totient := by
  classical
  have : NeZero q := ⟨hp.ne_zero⟩
  let S := Ico 1 (1+N)
  have hd (h : ℕ) : gapCollision q h h = if IsUnit (h : ZMod q) then 2 else 0 := by
    have hD := centered_gap_diagonal_prime q h hp hq
    by_cases hu : IsUnit (h : ZMod q)
    · simp only [centeredGapKernel, gapMultiplicity, hu, ite_true] at hD
      simp only [hu, ite_true]
      linarith
    · simp only [gapCollision, hu, ite_false]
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
    · simp [hu]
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
  rw [signed_variance_zero_total N q w hw]
  change (∑ h ∈ S, ∑ k ∈ S, w h * w k * gapCollision q h k) - _ = _
  rw [hsplit, hmain]
  simp_rw [ht, sum_add_distrib]
  unfold gapCongruenceCross gapNonunitMass
  ring

theorem zero_total_prime_cross_upper (N q : ℕ) (hp : q.Prime) (hq : 2 < q)
    (w : ℕ → ℝ) (hw : (∑ h ∈ Ico 1 (1+N), w h) = 0) :
    signedClassVariance N q w ≤
      2 * gapUnitSquareMass N q w + gapCongruenceCross N q 1 w + gapCongruenceCross N q (-1) w := by
  rw [zero_total_prime_cross_terms N q hp hq w hw]
  exact sub_le_self _ (by positivity)

/-- For two even gaps the same and opposite congruences can be checked on the
half gaps, since two is invertible modulo an odd prime. -/
theorem even_gap_congruence_half {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : h % 2 = 0) (hk : k % 2 = 0) (sign : ZMod q) :
    (h : ZMod q) = sign * (k : ZMod q) ↔
      ((h/2 : ℕ) : ZMod q) = sign * ((k/2 : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hp⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have he := congrArg ZMod.val hz
    have hcast : (2 : ZMod q) = ((2 : ℕ) : ZMod q) := by norm_num
    rw [hcast, ZMod.val_natCast_of_lt hq, ZMod.val_zero] at he
    omega
  have h₁ : (h : ZMod q) = 2 * ((h/2 : ℕ) : ZMod q) := by
    calc
      _ = ((2*(h/2) : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) (show h = 2 * (h/2) by omega)
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  have h₂ : (k : ZMod q) = 2 * ((k/2 : ℕ) : ZMod q) := by
    calc
      _ = ((2*(k/2) : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) (show k = 2 * (k/2) by omega)
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  conv_lhs => rw [h₁, h₂, mul_left_comm sign]
  exact ⟨mul_left_cancel₀ h2, fun he => congrArg ((2 : ZMod q) * ·) he⟩

theorem close_even_gaps_ne_congruent {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : h % 2 = 0) (hk : k % 2 = 0) (hlt : h < k) (hshort : k-h < 2*q) :
    (h : ZMod q) ≠ (k : ZMod q) := by
  intro he
  have hf := (even_gap_congruence_half hp hq hh hk 1).1 (by simpa using he)
  rw [one_mul] at hf
  have hd : (((k/2-h/2 : ℕ) : ZMod q)) = 0 := by
    rw [Nat.cast_sub (by omega : h/2 ≤ k/2), hf, sub_self]
  have hv := congrArg ZMod.val hd
  rw [ZMod.val_natCast_of_lt (by omega : k/2-h/2 < q), ZMod.val_zero] at hv
  omega

theorem small_even_gap_sum_ne_opposite {q h k : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hh : h % 2 = 0) (hk : k % 2 = 0) (hpos : 0 < h+k) (hshort : h+k < 2*q) :
    (h : ZMod q) ≠ -(k : ZMod q) := by
  intro he
  have hf := (even_gap_congruence_half hp hq hh hk (-1)).1 (by simpa using he)
  rw [neg_one_mul] at hf
  have hz : (((h/2+k/2 : ℕ) : ZMod q)) = 0 := by
    rw [Nat.cast_add, hf, neg_add_cancel]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega : h/2+k/2 < q), ZMod.val_zero] at hv
  omega

end GoldbachGapResidue
