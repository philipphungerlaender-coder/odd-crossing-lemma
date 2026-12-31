import OddCrossing.Gluing.Matrix

/-! The local form does not change if the same number is added to the numbers of all vertices. So one of the numbers can be zero. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix
open scoped Classical BigOperators

namespace OddCrossing

section Shift

variable {K ι : Type} [Field K] [Fintype ι] {L : ι → ι → Prop} {m n : ℕ}

/-- The coefficients of the powers of `x + c`. -/
def shiftMatrix (c : K) (m : ℕ) : Matrix (Fin m) (Fin m) K := fun a b => c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K)

theorem sum_shiftMatrix (c x : K) (b : Fin m) : ∑ a : Fin m, x ^ (a : ℕ) * shiftMatrix c m a b = (x + c) ^ (b : ℕ) := by
  have h1 : ∑ a : Fin m, x ^ (a : ℕ) * shiftMatrix c m a b =
      ∑ a ∈ range m, x ^ a * (c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K)) :=
    Fin.sum_univ_eq_sum_range (fun a => x ^ a * (c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K))) m
  rw [h1, add_pow]
  have h2 : range ((b : ℕ) + 1) ⊆ range m := range_subset_range.mpr b.isLt
  rw [← sum_subset h2]
  · exact sum_congr rfl fun a _ => by ring
  · intro a _ ha
    rw [mem_range, not_lt] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The coefficients for two variables. -/
def shiftMatrix2 (c : K) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) K := fun a b =>
  shiftMatrix c m a.1 b.1 * shiftMatrix c n a.2 b.2

theorem sum_shiftMatrix2 (c x y : K) (b : Fin m × Fin n) :
    ∑ a : Fin m × Fin n, (x ^ (a.1 : ℕ) * y ^ (a.2 : ℕ)) * shiftMatrix2 c m n a b = (x + c) ^ (b.1 : ℕ) * (y + c) ^ (b.2 : ℕ) := by
  rw [← sum_shiftMatrix c x, ← sum_shiftMatrix c y, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [shiftMatrix2]; ring

theorem wMatrix_shift (w y : ι → K) (c : K) : wMatrix w (fun v => y v + c) L m n =
    (shiftMatrix2 c m n)ᵀ * wMatrix w y L m n * shiftMatrix2 c m n := by
  ext s t
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wMatrix, mul_sum, sum_mul]
  have h1 : ∀ f : (Fin m × Fin n) → (Fin m × Fin n) → ι → ι → K,
      ∑ t', ∑ s', ∑ i, ∑ j, f t' s' i j = ∑ i, ∑ j, ∑ t', ∑ s', f t' s' i j := by
    intro f
    calc _ = ∑ t', ∑ i, ∑ s', ∑ j, f t' s' i j := sum_congr rfl fun t' _ => sum_comm
      _ = ∑ t', ∑ i, ∑ j, ∑ s', f t' s' i j := sum_congr rfl fun t' _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ t', ∑ j, ∑ s', f t' s' i j := sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_comm
  rw [h1]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ L i j
  · simp only [ite_eq_left h]
    rw [← sum_shiftMatrix2 c (y i) (y j) t, ← sum_shiftMatrix2 c (y j) (y i) s, add_sub_add_right_eq_sub, mul_assoc,
      sum_mul_sum, mul_sum]
    refine sum_congr rfl fun t' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  · simp only [ite_eq_right h, mul_zero, zero_mul, sum_const_zero]

theorem nodeWeight_shift (x : ι → K) (c : K) : nodeWeight (fun v => x v + c) = nodeWeight x := by
  funext i
  simp only [nodeWeight, add_sub_add_right_eq_sub]

theorem finrank_radical_shift_le (x : ι → K) (c : K) :
    finrank K (radical x L m n) ≤ finrank K (radical (fun v => x v + c) L m n) := by
  have h1 := finrank_radical_add_rank (L := L) (m := m) (n := n) x
  have h2 := finrank_radical_add_rank (L := L) (m := m) (n := n) fun v => x v + c
  rw [nodeWeight_shift, wMatrix_shift] at h2
  have h3 := (Matrix.rank_mul_le_left ((shiftMatrix2 c m n)ᵀ * wMatrix (nodeWeight x) x L m n) (shiftMatrix2 c m n)).trans
    (Matrix.rank_mul_le_right _ _)
  omega

/-- **Adding the same number to all numbers does not change the dimension of the radical.** -/
theorem finrank_radical_shift (x : ι → K) (c : K) :
    finrank K (radical (fun v => x v + c) L m n) = finrank K (radical x L m n) := by
  refine le_antisymm ?_ (finrank_radical_shift_le x c)
  have h := finrank_radical_shift_le (L := L) (m := m) (n := n) (fun v => x v + c) (-c)
  have e : (fun v => x v + c + -c) = x := funext fun v => add_neg_cancel_right _ _
  rwa [e] at h

end Shift

section Zero

variable {F : Type} [Field F]

/-- The numbers together with zero for the vertex `none`. -/
def withZero {A : Type} (x : A → F) : Option A → F := fun u => u.elim 0 x

variable {R : Type} [Fintype R] {L : Option R → Option R → Prop} {m n : ℕ}

theorem withZero_injective {K : Type} [Field K] {x : R → K} (hx : Function.Injective x) (hx0 : ∀ u, x u ≠ 0) :
    Function.Injective (withZero x) := by
  intro u w h
  rcases u with _ | u <;> rcases w with _ | w
  · rfl
  · exact absurd h.symm (hx0 w)
  · exact absurd h (hx0 u)
  · exact congrArg _ (hx h)

/-- **One of the numbers can be zero** if the other numbers have no algebraic relations. -/
theorem finrank_radical_withZero {K : Type} [Field K] {g : MvPolynomial R (ZMod 2) →+* K} (hg : Function.Injective g) {x : R → K}
    (hx : ∀ u, g (MvPolynomial.X u) = x u) :
    finrank K (radical (withZero x) L m n) ≤
      finrank (RatFun (Option R)) (radical (var : Option R → RatFun (Option R)) L m n) := by
  -- the polynomials with the value zero for the additional variable
  let π : MvPolynomial (Option R) (ZMod 2) →+* MvPolynomial R (ZMod 2) :=
    (MvPolynomial.aeval fun u : Option R => u.elim 0 MvPolynomial.X).toRingHom
  have hπ : ∀ u : Option R, π (MvPolynomial.X u) = u.elim 0 MvPolynomial.X := fun u => MvPolynomial.aeval_X _ u
  let x₂ : Option R → RatFun (Option R) := fun u => var u + -var none
  let g₂ : MvPolynomial R (ZMod 2) →+* RatFun (Option R) := (MvPolynomial.aeval fun u : R => x₂ (some u)).toRingHom
  have hg₂ : ∀ u, g₂ (MvPolynomial.X u) = x₂ (some u) := fun u => MvPolynomial.aeval_X _ u
  have h1 : ∀ u, (g.comp π) (MvPolynomial.X u) = withZero x u := by
    intro u
    rw [RingHom.comp_apply, hπ]
    rcases u with _ | u
    · exact map_zero g
    · exact hx u
  have h2 : ∀ u, (g₂.comp π) (MvPolynomial.X u) = x₂ u := by
    intro u
    rw [RingHom.comp_apply, hπ]
    rcases u with _ | u
    · simp [x₂]
    · exact hg₂ u
  have hx1 : Function.Injective (withZero x) := by
    refine withZero_injective (fun u w h => ?_) fun u h => ?_
    · rw [← hx, ← hx] at h
      exact MvPolynomial.X_injective (hg h)
    · rw [← hx] at h
      exact MvPolynomial.X_ne_zero u (hg (h.trans (map_zero g).symm))
  have hx2 : Function.Injective x₂ := fun u w h => var_injective (add_right_cancel h)
  have h3 := rank_map_le_injective g₂ hg ((polyMatrix L m n).map π)
  rw [Matrix.map_map, Matrix.map_map] at h3
  have h4 := rank_polyMatrix (L := L) (m := m) (n := n) (g.comp π) h1 hx1
  have h5 := rank_polyMatrix (L := L) (m := m) (n := n) (g₂.comp π) h2 hx2
  have h6 := finrank_radical_add_rank (L := L) (m := m) (n := n) (withZero x)
  have h7 := finrank_radical_add_rank (L := L) (m := m) (n := n) x₂
  have h8 := finrank_radical_shift (L := L) (m := m) (n := n) (var : Option R → RatFun (Option R)) (-var none)
  change ((polyMatrix L m n).map (g₂.comp π)).rank ≤ ((polyMatrix L m n).map (g.comp π)).rank at h3
  rw [← h8]
  change _ ≤ finrank _ (radical x₂ L m n)
  omega

end Zero

end OddCrossing
