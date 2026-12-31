import OddCrossing.Gluing.Common

/-! **Two disjoint parts.** The numbers of the cluster `H` tend to zero, and the powers of the variable are chosen such that the local
form falls apart into the local form without the cluster, the local form of the cluster, and the pairing between the cluster and all other
vertices. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix PowerSeries
open scoped Classical BigOperators

namespace OddCrossing

section Minus

variable {F R H : Type} [Field F] [Fintype R] [Fintype H]

/-- The sizes of the numbers. -/
def minusScale : R ⊕ H → ℕ := Sum.elim (fun _ => 0) fun _ => 4

theorem minusScale_inl (u : R) : minusScale (Sum.inl u : R ⊕ H) = 0 := rfl

theorem minusScale_inr (p : H) : minusScale (Sum.inr p : R ⊕ H) = 4 := rfl

theorem scaleSum_minus_inl (u : R) : scaleSum (minusScale (R := R) (H := H)) (Sum.inl u) = 0 := by
  rw [scaleSum]
  exact sum_eq_zero fun w _ => Nat.zero_min _

theorem scaleSum_minus_inr (p : H) : scaleSum (minusScale (R := R) (H := H)) (Sum.inr p) + 4 = 4 * Fintype.card H := by
  have h1 := sum_erase_add_self (inst := fun a b => Classical.propDecidable (a = b))
    (fun w : R ⊕ H => min (minusScale (Sum.inr p : R ⊕ H)) (minusScale w)) (Sum.inr p)
  rw [Fintype.sum_sum_type] at h1
  simp only [minusScale, Sum.elim_inl, Sum.elim_inr, min_self, Nat.min_zero, sum_const_zero, sum_const, card_univ,
    smul_eq_mul] at h1
  rw [scaleSum]
  simp only [minusScale, Sum.elim_inr]
  omega

variable (x : R → F) (y : H → F)

/-- The differences in the limit. -/
def minusDiff (v w : R ⊕ H) : F :=
  0 ^ (minusScale v - minusScale w) * (Sum.elim x y : R ⊕ H → F) v -
    0 ^ (minusScale w - minusScale v) * (Sum.elim x y : R ⊕ H → F) w

/-- The weights in the limit. -/
def minusWeight (v : R ⊕ H) : F := constantCoeff (scaleWeight minusScale (Sum.elim x y : R ⊕ H → F) v)

variable {x y}

theorem minusDiff_inl_inl (u w : R) : minusDiff x y (Sum.inl u) (Sum.inl w) = x u - x w := by simp [minusDiff, minusScale]

theorem minusDiff_inl_inr (u : R) (p : H) : minusDiff x y (Sum.inl u) (Sum.inr p) = x u := by simp [minusDiff, minusScale]

theorem minusDiff_inr_inl (p : H) (u : R) : minusDiff x y (Sum.inr p) (Sum.inl u) = -x u := by simp [minusDiff, minusScale]

theorem minusDiff_inr_inr (p q : H) : minusDiff x y (Sum.inr p) (Sum.inr q) = y p - y q := by simp [minusDiff, minusScale]

theorem minusDiff_ne (hx : Function.Injective x) (hx0 : ∀ u, x u ≠ 0) (hy : Function.Injective y) {v w : R ⊕ H} (h : v ≠ w) :
    minusDiff x y v w ≠ 0 := by
  rcases v with u | p <;> rcases w with w | q
  · rw [minusDiff_inl_inl, sub_ne_zero]; exact fun h' => h (congrArg _ (hx h'))
  · rw [minusDiff_inl_inr]; exact hx0 u
  · rw [minusDiff_inr_inl]; exact neg_ne_zero.mpr (hx0 w)
  · rw [minusDiff_inr_inr, sub_ne_zero]; exact fun h' => h (congrArg _ (hy h'))

theorem minusWeight_eq (v : R ⊕ H) : minusWeight x y v =
    ∏ w ∈ @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) univ v, (minusDiff x y v w)⁻¹ :=
  constantCoeff_scaleWeight v

theorem minusWeight_inl (u : R) : minusWeight x y (Sum.inl u) = nodeWeight x u * (x u ^ Fintype.card H)⁻¹ := by
  rw [minusWeight_eq, erase_inl, prod_disjSum, nodeWeight, ← prod_inv_distrib]
  congr 1
  · exact prod_congr rfl fun w _ => by rw [minusDiff_inl_inl]
  · rw [prod_congr rfl fun p _ => by rw [minusDiff_inl_inr], prod_const, card_univ, inv_pow]

theorem minusWeight_inr (p : H) : minusWeight x y (Sum.inr p) = (∏ u, (-x u))⁻¹ * nodeWeight y p := by
  rw [minusWeight_eq, erase_inr, prod_disjSum, nodeWeight, ← prod_inv_distrib, ← prod_inv_distrib]
  congr 1
  · exact prod_congr rfl fun u _ => by rw [minusDiff_inr_inl]
  · exact prod_congr rfl fun q _ => by rw [minusDiff_inr_inr]

section Index

/-- The pairs of exponents that are used. -/
abbrev MinusIndex (i k j m : ℕ) : Type := ((Fin m × Fin k) ⊕ ((Fin i × Fin (k + 1)) ⊕ (Fin j × Fin m))) ⊕ (Fin i × Fin (j - 1))

variable {i k j m : ℕ}

/-- The degree in the first variable. -/
def mdeg1 : MinusIndex i k j m → ℕ :=
  Sum.elim (Sum.elim (fun s => i + s.1) (Sum.elim (fun s => s.1) fun s => i + s.2)) fun s => s.1

/-- The degree in the second variable. -/
def mdeg2 : MinusIndex i k j m → ℕ :=
  Sum.elim (Sum.elim (fun s => j + s.2) (Sum.elim (fun s => j - 1 + s.2) fun s => s.1)) fun s => s.2

/-- The power of the variable for a pair of exponents. -/
def mshift : MinusIndex i k j m → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun s => 4 * (i - s.1) - 1) fun s => 4 * (j - s.1) - 3))
    fun s => 4 * (i - s.1) + 4 * (j - s.2) - 6

theorem mdeg1_lt (s : MinusIndex i k j m) : mdeg1 s < m + i := by
  rcases s with (s | s | s) | s <;> simp only [mdeg1, Sum.elim_inl, Sum.elim_inr] <;>
    have h1 := s.1.isLt <;> have h2 := s.2.isLt <;> omega

theorem mdeg2_lt (s : MinusIndex i k j m) (hj : 1 ≤ j) : mdeg2 s < k + j := by
  rcases s with (s | s | s) | s <;> simp only [mdeg2, Sum.elim_inl, Sum.elim_inr] <;>
    have h1 := s.1.isLt <;> have h2 := s.2.isLt <;> omega

/-- The inequalities for the exponents of the three kinds of arcs. -/
def MinusOK (T c α β : ℕ) : Prop := 4 * T ≤ c + 4 * β + 4 ∧ 4 * T ≤ c + 4 * α + 4 ∧ 8 * T ≤ c + 4 * α + 4 * β + 12

theorem minusOK_index {T : ℕ} (hT : T = i + j) (s t : MinusIndex i k j m) :
    MinusOK T (mshift s + mshift t) (mdeg1 t + mdeg2 s) (mdeg2 t + mdeg1 s) := by
  unfold MinusOK
  rcases s with (s | s | s) | s <;> rcases t with (t | t | t) | t <;>
    simp only [mdeg1, mdeg2, mshift, Sum.elim_inl, Sum.elim_inr] <;>
    have h1 := s.1.isLt <;> have h2 := s.2.isLt <;> have h3 := t.1.isLt <;> have h4 := t.2.isLt <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem minus_order {T c α β : ℕ} (hT : Fintype.card H = T) (h : MinusOK T c α β) (v w : R ⊕ H) :
    scaleSum (minusScale (R := R) (H := H)) v + scaleSum (minusScale (R := R) (H := H)) w ≤
      c + α * minusScale v + β * minusScale w + min (minusScale v) (minusScale w) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases v with u | p <;> rcases w with w | q
  · rw [scaleSum_minus_inl, scaleSum_minus_inl]; omega
  · have h9 := scaleSum_minus_inr (R := R) q
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  · have h9 := scaleSum_minus_inr (R := R) p
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  · have h8 := scaleSum_minus_inr (R := R) p
    have h9 := scaleSum_minus_inr (R := R) q
    rw [minusScale_inr, minusScale_inr]; omega

end Index

section Limit

variable (x y) in
/-- A term of the limit. -/
def minusTerm (c α β : ℕ) (v w : R ⊕ H) : F :=
  0 ^ (c + α * minusScale v + β * minusScale w + min (minusScale v) (minusScale w) - (scaleSum minusScale v + scaleSum minusScale w)) *
    (minusWeight x y v * minusWeight x y w * minusDiff x y v w *
      ((Sum.elim x y : R ⊕ H → F) v ^ α * (Sum.elim x y : R ⊕ H → F) w ^ β))

variable {L : R ⊕ H → R ⊕ H → Prop}

theorem minus_entry (c α β : ℕ) : constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L c α β) =
    ∑ v, ∑ w, if v ≠ w ∧ L v w then minusTerm x y c α β v w else 0 := by
  refine (constantCoeff_scaleEntry c α β).trans (sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_)
  by_cases h : v ≠ w ∧ L v w
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem minusTerm_eq_zero {c α β : ℕ} {v w : R ⊕ H} (h : scaleSum (minusScale (R := R) (H := H)) v +
    scaleSum (minusScale (R := R) (H := H)) w < c + α * minusScale v + β * minusScale w + min (minusScale v) (minusScale w)) :
    minusTerm x y c α β v w = 0 := by
  rw [minusTerm, zero_pow (by omega), zero_mul]

theorem minusTerm_ite {c α β : ℕ} {v w : R ⊕ H} (h : minusTerm x y c α β v w = 0) :
    (if v ≠ w ∧ L v w then minusTerm x y c α β v w else 0) = 0 := by rw [h, ite_self]

/-- The entries that vanish. -/
theorem minus_entry_zero {T c α β : ℕ} (hT : Fintype.card H = T) (h0 : 0 < c) (h1 : 4 * T < c + 4 * β + 4)
    (h2 : 4 * T < c + 4 * α + 4) (h3 : 8 * T < c + 4 * α + 4 * β + 12) :
    constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L c α β) = 0 := by
  rw [minus_entry]
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => minusTerm_ite (minusTerm_eq_zero ?_)
  rcases v with u | p <;> rcases w with w | q
  · rw [scaleSum_minus_inl, scaleSum_minus_inl]; omega
  · have h9 := scaleSum_minus_inr (R := R) q
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  · have h9 := scaleSum_minus_inr (R := R) p
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  · have h8 := scaleSum_minus_inr (R := R) p
    have h9 := scaleSum_minus_inr (R := R) q
    rw [minusScale_inr, minusScale_inr]; omega

/-- The block for the polynomials without the cluster. -/
theorem minus_entry_outer {T α β : ℕ} (hT : Fintype.card H = T) (hx0 : ∀ u, x u ≠ 0) :
    constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L 0 (T + α) (T + β)) =
      ∑ u, ∑ w, if u ≠ w ∧ L (Sum.inl u) (Sum.inl w) then nodeWeight x u * nodeWeight x w * (x u - x w) * (x u ^ α * x w ^ β)
        else 0 := by
  have hz1 : ∀ (p : H) w, minusTerm x y 0 (T + α) (T + β) (Sum.inr p) w = 0 := by
    intro p w
    refine minusTerm_eq_zero ?_
    have h9 := scaleSum_minus_inr (R := R) p
    rcases w with w | q
    · rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
    · have h10 := scaleSum_minus_inr (R := R) q
      rw [minusScale_inr, minusScale_inr]; omega
  have hz2 : ∀ (u : R) (p : H), minusTerm x y 0 (T + α) (T + β) (Sum.inl u) (Sum.inr p) = 0 := by
    intro u p
    refine minusTerm_eq_zero ?_
    have h9 := scaleSum_minus_inr (R := R) p
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  rw [minus_entry, Fintype.sum_sum_type, sum_eq_zero fun (p : H) _ => sum_eq_zero fun w _ => minusTerm_ite (hz1 p w), add_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun (p : H) _ => minusTerm_ite (hz2 u p), add_zero]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : u ≠ w ∧ L (Sum.inl u) (Sum.inl w)
  · have := hx0 u; have := hx0 w
    rw [ite_eq_left h, ite_eq_left ⟨fun h' => h.1 (Sum.inl_injective h'), h.2⟩, minusTerm, scaleSum_minus_inl, scaleSum_minus_inl,
      minusScale_inl, minusScale_inl, show 0 + (T + α) * 0 + (T + β) * 0 + min 0 0 - (0 + 0) = 0 by omega, pow_zero,
      minusWeight_inl, minusWeight_inl, minusDiff_inl_inl, hT]
    simp only [Sum.elim_inl, pow_add]
    field_simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨fun e => h'.1 (congrArg _ e), h'.2⟩]

/-- The block for the polynomials of the cluster. -/
theorem minus_entry_inner {T c α β : ℕ} (hT : Fintype.card H = T) (hc : c + 4 * α + 4 * β + 12 = 8 * T) (hα : α + 3 ≤ T)
    (hβ : β + 3 ≤ T) :
    constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L c α β) = (∏ u, (-x u))⁻¹ ^ 2 *
      ∑ p, ∑ q, if p ≠ q ∧ L (Sum.inr p) (Sum.inr q) then nodeWeight y p * nodeWeight y q * (y p - y q) * (y p ^ α * y q ^ β)
        else 0 := by
  have hz1 : ∀ (u : R) w, minusTerm x y c α β (Sum.inl u) w = 0 := by
    intro u w
    refine minusTerm_eq_zero ?_
    rcases w with w | q
    · rw [scaleSum_minus_inl, scaleSum_minus_inl, minusScale_inl, minusScale_inl]; omega
    · have h10 := scaleSum_minus_inr (R := R) q
      rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  have hz2 : ∀ (p : H) (u : R), minusTerm x y c α β (Sum.inr p) (Sum.inl u) = 0 := by
    intro p u
    refine minusTerm_eq_zero ?_
    have h9 := scaleSum_minus_inr (R := R) p
    rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  rw [minus_entry, Fintype.sum_sum_type, sum_eq_zero fun (u : R) _ => sum_eq_zero fun w _ => minusTerm_ite (hz1 u w), zero_add,
    mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun (u : R) _ => minusTerm_ite (hz2 p u), zero_add, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : p ≠ q ∧ L (Sum.inr p) (Sum.inr q)
  · have h8 := scaleSum_minus_inr (R := R) p
    have h9 := scaleSum_minus_inr (R := R) q
    rw [ite_eq_left h, ite_eq_left ⟨fun h' => h.1 (Sum.inr_injective h'), h.2⟩, minusTerm, minusScale_inr, minusScale_inr,
      show c + α * 4 + β * 4 + min 4 4 - (scaleSum minusScale (Sum.inr p) + scaleSum minusScale (Sum.inr q)) = 0 by omega, pow_zero,
      minusWeight_inr, minusWeight_inr, minusDiff_inr_inr]
    simp only [Sum.elim_inr]
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨fun e => h'.1 (congrArg _ e), h'.2⟩, mul_zero]

/-- The arcs from the cluster to the other vertices, together with a vertex without arcs. -/
def crossRel (L : R ⊕ H → R ⊕ H → Prop) (p : H) (u : Option R) : Prop := u.elim False fun u => L (Sum.inr p) (Sum.inl u)

theorem nodeWeight_withZero_some (hx0 : ∀ u, x u ≠ 0) (u : R) :
    nodeWeight (withZero x) (some u) * withZero x (some u) = nodeWeight x u := by
  rw [nodeWeight, nodeWeight, prod_erase_some]
  simp only [withZero, Option.elim_some, Option.elim_none, sub_zero, mul_inv]
  have := hx0 u
  field_simp

/-- The sum over the arcs from the cluster to the other vertices in terms of the pairing. -/
theorem sum_crossRel (hx0 : ∀ u, x u ≠ 0) (α β : ℕ) : ∑ p, ∑ u : Option R, (if crossRel L p u then nodeWeight y p *
    nodeWeight (withZero x) u * withZero x u * (y p ^ α * withZero x u ^ β) else 0) =
      ∑ p, ∑ u, if L (Sum.inr p) (Sum.inl u) then nodeWeight y p * nodeWeight x u * (y p ^ α * x u ^ β) else 0 := by
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_option, ite_eq_right (show ¬crossRel L p none from id), zero_add]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : L (Sum.inr p) (Sum.inl u)
  · rw [ite_eq_left h, ite_eq_left (show crossRel L p (some u) from h), mul_assoc (nodeWeight y p), nodeWeight_withZero_some hx0]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬crossRel L p (some u) from h)]

/-- The block for the arcs from the cluster to the other vertices. -/
theorem minus_entry_from {T c α β : ℕ} (hT : Fintype.card H = T) (hc : c + 4 * α + 4 = 4 * T) (hα : α + 2 ≤ T)
    (hx0 : ∀ u, x u ≠ 0) :
    constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L c α (T - 1 + β)) = -(∏ u, (-x u))⁻¹ *
      ∑ p, ∑ u : Option R, if crossRel L p u then nodeWeight y p * nodeWeight (withZero x) u * withZero x u *
        (y p ^ α * withZero x u ^ β) else 0 := by
  have hz1 : ∀ (u : R) w, minusTerm x y c α (T - 1 + β) (Sum.inl u) w = 0 := by
    intro u w
    refine minusTerm_eq_zero ?_
    rcases w with w | q
    · rw [scaleSum_minus_inl, scaleSum_minus_inl, minusScale_inl, minusScale_inl]; omega
    · have h10 := scaleSum_minus_inr (R := R) q
      rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
  have hz2 : ∀ (p q : H), minusTerm x y c α (T - 1 + β) (Sum.inr p) (Sum.inr q) = 0 := by
    intro p q
    refine minusTerm_eq_zero ?_
    have h8 := scaleSum_minus_inr (R := R) p
    have h9 := scaleSum_minus_inr (R := R) q
    rw [minusScale_inr, minusScale_inr]; omega
  rw [sum_crossRel hx0, minus_entry, Fintype.sum_sum_type, sum_eq_zero fun (u : R) _ => sum_eq_zero fun w _ =>
    minusTerm_ite (hz1 u w), zero_add, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun (q : H) _ => minusTerm_ite (hz2 p q), add_zero, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : L (Sum.inr p) (Sum.inl u)
  · have h9 := scaleSum_minus_inr (R := R) p
    have := hx0 u
    rw [ite_eq_left ⟨Sum.inr_ne_inl, h⟩, ite_eq_left h, minusTerm, minusScale_inl, minusScale_inr,
      show c + α * 4 + (T - 1 + β) * 0 + min 4 0 - (scaleSum minusScale (Sum.inr p) + scaleSum minusScale (Sum.inl u)) = 0 by
        rw [scaleSum_minus_inl]; omega, pow_zero, minusWeight_inr, minusWeight_inl, minusDiff_inr_inl, hT,
      show T = T - 1 + 1 by omega]
    simp only [Sum.elim_inl, Sum.elim_inr, pow_add, pow_one, Nat.add_sub_cancel]
    field_simp
  · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h, mul_zero]

/-- The block for the arcs from the other vertices to the cluster. It can be written with the arcs from the cluster. -/
theorem minus_entry_to {T c α β : ℕ} (hL : IsTournament L) (hT : Fintype.card H = T) (hc : c + 4 * β + 4 = 4 * T) (hβ : β + 2 ≤ T)
    (hx0 : ∀ u, x u ≠ 0) (hy : Function.Injective y) :
    constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L c (T - 1 + α) β) = -(∏ u, (-x u))⁻¹ *
      ∑ p, ∑ u : Option R, if crossRel L p u then nodeWeight y p * nodeWeight (withZero x) u * withZero x u *
        (y p ^ β * withZero x u ^ α) else 0 := by
  have hz1 : ∀ (p : H) w, minusTerm x y c (T - 1 + α) β (Sum.inr p) w = 0 := by
    intro p w
    refine minusTerm_eq_zero ?_
    have h9 := scaleSum_minus_inr (R := R) p
    rcases w with w | q
    · rw [scaleSum_minus_inl, minusScale_inl, minusScale_inr]; omega
    · have h10 := scaleSum_minus_inr (R := R) q
      rw [minusScale_inr, minusScale_inr]; omega
  have hz2 : ∀ (u w : R), minusTerm x y c (T - 1 + α) β (Sum.inl u) (Sum.inl w) = 0 := by
    intro u w
    refine minusTerm_eq_zero ?_
    rw [scaleSum_minus_inl, scaleSum_minus_inl, minusScale_inl, minusScale_inl]; omega
  rw [sum_crossRel hx0, minus_entry, Fintype.sum_sum_type, sum_eq_zero fun (p : H) _ => sum_eq_zero fun w _ =>
    minusTerm_ite (hz1 p w), add_zero, sum_comm (s := univ (α := H)), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun (w : R) _ => minusTerm_ite (hz2 u w), zero_add]
  have h2 : ∑ p, nodeWeight y p * y p ^ β = 0 := sum_nodeWeight_pow hy (by omega)
  have h3 : ∀ p, (if (Sum.inl u : R ⊕ H) ≠ Sum.inr p ∧ L (Sum.inl u) (Sum.inr p) then
      minusTerm x y c (T - 1 + α) β (Sum.inl u) (Sum.inr p) else 0) =
      -(∏ u, (-x u))⁻¹ * (if L (Sum.inr p) (Sum.inl u) then nodeWeight y p * nodeWeight x u * (y p ^ β * x u ^ α) else 0) +
      (∏ u, (-x u))⁻¹ * (nodeWeight x u * x u ^ α) * (nodeWeight y p * y p ^ β) := by
    intro p
    have h4 : (Sum.inl u : R ⊕ H) ≠ Sum.inr p := Sum.inl_ne_inr
    by_cases h : L (Sum.inl u) (Sum.inr p)
    · have h9 := scaleSum_minus_inr (R := R) p
      have := hx0 u
      rw [ite_eq_left ⟨h4, h⟩, ite_eq_right ((hL _ _ h4).mp h), minusTerm, minusScale_inl, minusScale_inr,
        show c + (T - 1 + α) * 0 + β * 4 + min 0 4 - (scaleSum minusScale (Sum.inl u) + scaleSum minusScale (Sum.inr p)) = 0 by
          rw [scaleSum_minus_inl]; omega, pow_zero, minusWeight_inr, minusWeight_inl, minusDiff_inl_inr, hT,
        show T = T - 1 + 1 by omega]
      simp only [Sum.elim_inl, Sum.elim_inr, pow_add, pow_one, Nat.add_sub_cancel]
      field_simp
      ring
    · rw [ite_eq_right fun h' => h h'.2, ite_eq_left (by_contra fun h' => h ((hL _ _ h4).mpr h'))]
      ring
  rw [sum_congr rfl fun p _ => h3 p, sum_add_distrib, ← mul_sum, ← mul_sum, h2, mul_zero, add_zero]

/-- The matrix of the limit. -/
theorem minus_limit (hL : IsTournament L) {i k j m : ℕ} (hH : Fintype.card H = i + j) (hj : 1 ≤ j) (hx0 : ∀ u, x u ≠ 0)
    (hy : Function.Injective y) :
    (Matrix.of fun a b : MinusIndex i k j m => constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L
      (mshift a + mshift b) (mdeg1 b + mdeg2 a) (mdeg2 b + mdeg1 a))) =
      fromBlocks (fromBlocks (wMatrix (nodeWeight x) x (fun u w => L (Sum.inl u) (Sum.inl w)) m k) 0 0
        (fromBlocks 0 (-(∏ u, (-x u))⁻¹ • crossMatrix (withZero x) y (crossRel L) i (k + 1) j m)
          (-(∏ u, (-x u))⁻¹ • (crossMatrix (withZero x) y (crossRel L) i (k + 1) j m)ᵀ) 0)) 0 0
        ((∏ u, (-x u))⁻¹ ^ 2 • wMatrix (nodeWeight y) y (fun p q => L (Sum.inr p) (Sum.inr q)) i (j - 1)) := by
  ext a b
  rw [Matrix.of_apply]
  rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b <;>
    simp only [mdeg1, mdeg2, mshift, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] <;>
    have h1 := a.1.isLt <;> have h2 := a.2.isLt <;> have h3 := b.1.isLt <;> have h4 := b.2.isLt
  · rw [show i + (b.1 : ℕ) + (j + a.2) = i + j + (b.1 + a.2) by omega, show j + (b.2 : ℕ) + (i + a.1) = i + j + (b.2 + a.1) by
      omega, minus_entry_outer hH hx0, wMatrix]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [pow_add, pow_add]; ring
    · rfl
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [show i + (b.2 : ℕ) + (j - 1 + a.2) = i + j - 1 + (a.2 + b.2) by omega,
      minus_entry_to hL hH (by omega) (by omega) hx0 hy, crossMatrix, add_comm (b.1 : ℕ)]
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [show j - 1 + (b.2 : ℕ) + (i + a.2) = i + j - 1 + (b.2 + a.2) by omega, minus_entry_from hH (by omega) (by omega) hx0,
      crossMatrix]
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact minus_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [minus_entry_inner hH (by omega) (by omega) (by omega), wMatrix]
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [pow_add, pow_add]; ring
    · rfl

/-- **A cluster and all other vertices.** The radical of the local form for the degrees less than `m + i` and less than `k + j` is at
most as large as the sum of the radical without the cluster for the degrees less than `m` and `k`, the radical of the cluster for
the degrees less than `i` and `j - 1`, and the defect of the pairing between the cluster and all other vertices. -/
theorem finrank_radical_minus [Algebra (ZMod 2) F] (hL : IsTournament L) (hx : Function.Injective x) (hx0 : ∀ u, x u ≠ 0)
    (hy : Function.Injective y) {i k j m : ℕ} (hH : Fintype.card H = i + j) (hj : 1 ≤ j) :
    finrank (RatFun (R ⊕ H)) (radical (var : R ⊕ H → RatFun (R ⊕ H)) L (m + i) (k + j)) +
      2 * (crossMatrix (withZero x) y (crossRel L) i (k + 1) j m).rank ≤
      finrank F (radical x (fun u w => L (Sum.inl u) (Sum.inl w)) m k) +
        finrank F (radical y (fun p q => L (Sum.inr p) (Sum.inr q)) i (j - 1)) + i * (k + 1) + j * m := by
  have h1 := finrank_radical_scales (lam := minusScale) (z := (Sum.elim x y : R ⊕ H → F)) (L := L)
    (fun a : MinusIndex i k j m => (⟨mdeg1 a, mdeg1_lt a⟩ : Fin (m + i))) (fun a => (⟨mdeg2 a, mdeg2_lt a hj⟩ : Fin (k + j))) mshift
    (fun v w h => by rw [constantCoeff_scaleDiff]; exact minusDiff_ne hx hx0 hy h)
    (fun a b v w _ => minus_order hH (minusOK_index rfl a b) v w)
  have h2 := minus_limit (x := x) (y := y) hL (i := i) (k := k) (j := j) (m := m) hH hj hx0 hy
  change finrank _ _ + (Matrix.of fun a b : MinusIndex i k j m => constantCoeff (scaleEntry minusScale (Sum.elim x y : R ⊕ H → F) L
    (mshift a + mshift b) (mdeg1 b + mdeg2 a) (mdeg2 b + mdeg1 a))).rank ≤ _ at h1
  rw [h2] at h1
  have h3 : (∏ u, (-x u))⁻¹ ≠ 0 := inv_ne_zero (prod_ne_zero_iff.mpr fun u _ => neg_ne_zero.mpr (hx0 u))
  have h5 := rank_blocks_le (wMatrix (nodeWeight x) x (fun u w => L (Sum.inl u) (Sum.inl w)) m k)
    (crossMatrix (withZero x) y (crossRel L) i (k + 1) j m) (neg_ne_zero.mpr h3)
  have h6 := finrank_radical_add_rank (L := fun u w => L (Sum.inl u) (Sum.inl w)) (m := m) (n := k) x
  have h7 := finrank_radical_add_rank (L := fun p q => L (Sum.inr p) (Sum.inr q)) (m := i) (n := j - 1) y
  have h8 := rank_smul_ne (pow_ne_zero 2 h3) (wMatrix (nodeWeight y) y (fun p q => L (Sum.inr p) (Sum.inr q)) i (j - 1))
  have h9 := le_trans (add_le_add h5 (le_of_eq h8.symm)) (rank_add_blocks _ _)
  have h10 : (m + i) * (k + j) = m * k + i * (k + 1) + j * m + i * (j - 1) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  omega

end Limit

end Minus

end OddCrossing
