import OddCrossing.Pairing.Value
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-! The value of a pair of sets is the determinant of the matrix of the arcs with an additional row and an additional column of ones. So a
system of linear equations with this matrix has only the zero solution if the value is one. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix
open scoped Classical BigOperators

namespace OddCrossing

section Bordered

variable {F : Type} [Field F] {k : ℕ}

/-- The determinant of a matrix bordered by a column, a row and `0`. -/
theorem det_bordered (A : Matrix (Fin k) (Fin k) F) (u v : Fin k → F) :
    (fromBlocks A (replicateCol Unit u) (replicateRow Unit v) 0).det =
      (A - replicateCol Unit u * replicateRow Unit v).det - A.det := by
  set N := fromBlocks A (replicateCol Unit u) (replicateRow Unit v) (1 : Matrix Unit Unit F) with hN
  have h1 : fromBlocks A (replicateCol Unit u) (replicateRow Unit v) 0 =
      N.updateCol (Sum.inr ()) ((fun i => N i (Sum.inr ())) + Sum.elim (fun _ => (0 : F)) (fun _ => -1)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [N]
  rw [h1, det_updateCol_add, updateCol_eq_self]
  have h2 : N.updateCol (Sum.inr ()) (Sum.elim (fun _ => (0 : F)) (fun _ => -1)) =
      fromBlocks A 0 (replicateRow Unit v) (-1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [N]
  rw [h2, det_fromBlocks_zero₁₂, hN, det_fromBlocks_one₂₂, det_unique (-1 : Matrix Unit Unit F)]
  simp only [Matrix.neg_apply, one_apply_eq, mul_neg, mul_one]
  ring

end Bordered

section Det

variable {V : Type} {L : V → V → Prop} {s : ℕ}

/-- The number of the bijections is a determinant modulo two. -/
theorem det_arcs {X Y : Finset V} (a : Fin s ≃ {v // v ∈ X}) (b : Fin s ≃ {v // v ∈ Y}) :
    (Matrix.of fun u p => if L (a p).val (b u).val then (1 : ZMod 2) else 0).det = matchingCount L X Y := by
  have h1 : matchingCount L X Y = #{σ : Equiv.Perm (Fin s) | ∀ i, L (a i).val (b (σ i)).val} := by
    rw [matchingCount, ← Fintype.card_subtype]
    refine (Fintype.card_congr ?_).symm
    refine (Equiv.equivCongr a b).subtypeEquiv fun σ => ?_
    constructor
    · intro h x
      have h2 := h (a.symm x)
      rw [a.apply_symm_apply] at h2
      exact h2
    · intro h i
      have h2 := h (a i)
      simpa [Equiv.equivCongr] using h2
  rw [h1, Matrix.det_apply, ← sum_boole]
  refine sum_congr rfl fun σ _ => ?_
  have h2 : ∀ (z : ℤˣ) (c : ZMod 2), z • c = c := by
    intro z c
    rcases Int.units_eq_one_or z with rfl | rfl
    · exact one_smul _ c
    · rw [Units.neg_smul, one_smul]; exact CharTwo.neg_eq c
  rw [h2]
  simp only [Matrix.of_apply]
  rw [prod_boole]
  simp

/-- The matrix of the arcs with an additional row and an additional column. -/
def borderMatrix (K : Type) [Field K] {ι κ : Type} (L : V → V → Prop) (a : ι → V) (b : κ → V) : Matrix (κ ⊕ Unit) (ι ⊕ Unit) K :=
  fromBlocks (Matrix.of fun u p => if L (a p) (b u) then 1 else 0) (replicateCol Unit fun _ => 1) (replicateRow Unit fun _ => 1) 0

theorem det_borderMatrix_two (hL : IsTournament L) {X Y : Finset V} (hXY : Disjoint X Y) (a : Fin s ≃ {v // v ∈ X})
    (b : Fin s ≃ {v // v ∈ Y}) :
    (borderMatrix (ZMod 2) L (fun p => (a p).val) fun u => (b u).val).det = pairValue L X Y := by
  rw [borderMatrix, det_bordered, det_arcs a b, pairValue, CharTwo.sub_eq_add, add_comm]
  congr 1
  rw [← det_arcs b a, ← Matrix.det_transpose]
  congr 1
  ext u p
  have h1 : (a u).val ≠ (b p).val := fun h => disjoint_left.mp hXY (a u).property (h ▸ (b p).property)
  have h2 := hL _ _ h1
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, replicateCol, replicateRow,
    Fintype.univ_unit, sum_singleton, mul_one]
  by_cases h : L (a u).val (b p).val
  · rw [ite_eq_left h, ite_eq_right (h2.mp h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (by_contra fun h' => h (h2.mpr h')), zero_sub]
    exact CharTwo.neg_eq 1

/-- The determinant over a larger field. -/
theorem det_borderMatrix {K : Type} [Field K] [Algebra (ZMod 2) K] (hL : IsTournament L) {X Y : Finset V} (hXY : Disjoint X Y)
    (a : Fin s ≃ {v // v ∈ X}) (b : Fin s ≃ {v // v ∈ Y}) :
    (borderMatrix K L (fun p => (a p).val) fun u => (b u).val).det = algebraMap (ZMod 2) K (pairValue L X Y) := by
  rw [← det_borderMatrix_two hL hXY a b, RingHom.map_det]
  congr 1
  ext u p
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  rcases u with u | u <;> rcases p with p | p <;> simp [borderMatrix, replicateCol, replicateRow]

end Det

section Solutions

variable {V : Type} {L : V → V → Prop} {s : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem sum_over_equiv {X : Finset V} (a : Fin s ≃ {v // v ∈ X}) (f : V → K) : ∑ p, f (a p).val = ∑ v ∈ X, f v := by
  rw [← Finset.sum_coe_sort X]
  exact Equiv.sum_comp a fun v : {v // v ∈ X} => f v.val

/-- **Only the zero solution** if the pair has the value one. -/
theorem zero_of_pairValue (hL : IsTournament L) {X Y : Finset V} (hXY : Disjoint X Y) (hX : #X = s) (hY : #Y = s)
    (h : pairValue L X Y = 1) {g : V → K} (h0 : ∑ v ∈ X, g v = 0) {c : K}
    (hc : ∀ u ∈ Y, ∑ v ∈ X, (if L v u then g v else 0) = c) : (∀ v ∈ X, g v = 0) ∧ c = 0 := by
  let a : Fin s ≃ {v // v ∈ X} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let b : Fin s ≃ {v // v ∈ Y} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  have h1 := det_borderMatrix (K := K) hL hXY a b
  rw [h, map_one] at h1
  have h2 : borderMatrix K L (fun p => (a p).val) (fun u => (b u).val) *ᵥ Sum.elim (fun p => g (a p).val) (fun _ => -c) = 0 := by
    funext u
    rcases u with u | u
    · simp only [borderMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl,
        Sum.elim_inr, Matrix.of_apply, replicateCol, Fintype.univ_unit, sum_singleton, Pi.zero_apply, one_mul]
      have h3 := hc (b u).val (b u).property
      rw [← sum_over_equiv a] at h3
      refine Eq.trans ?_ (sub_eq_zero.mpr h3)
      rw [sub_eq_add_neg]
      congr 1
      exact sum_congr rfl fun p _ => by split_ifs <;> simp
    · simp only [borderMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl,
        Sum.elim_inr, Matrix.of_apply, replicateRow, Fintype.univ_unit, sum_singleton, Pi.zero_apply, one_mul, Matrix.zero_apply,
        zero_mul, add_zero]
      rw [sum_over_equiv a g, h0]
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [h1]; exact one_ne_zero) h2
  constructor
  · intro v hv
    have h4 := congrFun h3 (Sum.inl (a.symm ⟨v, hv⟩))
    simpa using h4
  · have h4 := congrFun h3 (Sum.inr ())
    simpa using h4

/-- The names of the first row and of the other rows. -/
def splitFirst (s : ℕ) : Unit ⊕ (Fin s ⊕ Unit) ≃ Fin (s + 1) ⊕ Unit where
  toFun := Sum.elim (fun _ => Sum.inl 0) (Sum.map Fin.succ id)
  invFun := Sum.elim (Fin.cases (Sum.inl ()) fun i => Sum.inr (Sum.inl i)) fun u => Sum.inr (Sum.inr u)
  left_inv := by rintro (u | u | u) <;> simp
  right_inv := by
    rintro (u | u)
    · refine Fin.cases ?_ (fun i => ?_) u <;> simp
    · simp

/-- **Cramer's rule for one more vertex on both sides.** -/
theorem pairValue_mul (hL : IsTournament L) {X Y : Finset V} {k₁ k₂ : V} (hk₁ : k₁ ∉ X) (hk₂ : k₂ ∉ Y)
    (hXY : Disjoint (insert k₁ X) (insert k₂ Y)) (hX : #X = s) (hY : #Y = s) {g : V → K} (h0 : ∑ v ∈ insert k₁ X, g v = 0) {c : K}
    (hc : ∀ u ∈ Y, ∑ v ∈ insert k₁ X, (if L v u then g v else 0) = c) :
    algebraMap (ZMod 2) K (pairValue L (insert k₁ X) (insert k₂ Y)) * g k₁ =
      algebraMap (ZMod 2) K (pairValue L X Y) * (∑ v ∈ insert k₁ X, (if L v k₂ then g v else 0) - c) := by
  let a : Fin s ≃ {v // v ∈ X} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let b : Fin s ≃ {v // v ∈ Y} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  let a' : Fin (s + 1) ≃ {v // v ∈ insert k₁ X} :=
    (finSuccEquiv s).trans ((Equiv.optionCongr a).trans (Finset.subtypeInsertEquivOption hk₁).symm)
  let b' : Fin (s + 1) ≃ {v // v ∈ insert k₂ Y} :=
    (finSuccEquiv s).trans ((Equiv.optionCongr b).trans (Finset.subtypeInsertEquivOption hk₂).symm)
  have a0 : (a' 0).val = k₁ := by simp [a', Finset.subtypeInsertEquivOption]
  have a1 : ∀ i, (a' (Fin.succ i)).val = (a i).val := fun i => by simp [a', Finset.subtypeInsertEquivOption]
  have b0 : (b' 0).val = k₂ := by simp [b', Finset.subtypeInsertEquivOption]
  have b1 : ∀ i, (b' (Fin.succ i)).val = (b i).val := fun i => by simp [b', Finset.subtypeInsertEquivOption]
  have hXY' : Disjoint X Y := hXY.mono (subset_insert _ _) (subset_insert _ _)
  obtain ⟨M, hM⟩ : ∃ M, M = borderMatrix K L (fun p => (a' p).val) fun u => (b' u).val := ⟨_, rfl⟩
  have h1 : M.det = algebraMap (ZMod 2) K (pairValue L (insert k₁ X) (insert k₂ Y)) := hM ▸ det_borderMatrix hL hXY a' b'
  have h2 := det_borderMatrix (K := K) hL hXY' a b
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ∑ v ∈ insert k₁ X, (if L v k₂ then g v else 0) - c := ⟨_, rfl⟩
  let w : Fin (s + 1) ⊕ Unit → K := Sum.elim (fun p => g (a' p).val) fun _ => -c
  -- the equations
  have hrow : ∀ u, (M *ᵥ w) (Sum.inl u) = ∑ v ∈ insert k₁ X, (if L v (b' u).val then g v else 0) - c := by
    intro u
    rw [← sum_over_equiv a' fun v => if L v (b' u).val then g v else 0, sub_eq_add_neg]
    simp only [hM, w, borderMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, replicateCol, Fintype.univ_unit, sum_singleton, one_mul]
    congr 1
    exact sum_congr rfl fun p _ => by split_ifs <;> simp
  have h3 : M *ᵥ w = Pi.single (Sum.inl 0) θ := by
    funext u
    rcases u with u | u
    · rw [hrow]
      refine Fin.cases ?_ (fun u => ?_) u
      · rw [b0, Pi.single_eq_same, hθ]
      · rw [b1, hc _ (b u).property, sub_self, Pi.single_eq_of_ne]
        exact fun h => Fin.succ_ne_zero u (Sum.inl_injective h)
    · rw [Pi.single_eq_of_ne Sum.inr_ne_inl]
      simp only [hM, w, borderMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, replicateRow, Fintype.univ_unit, sum_singleton, one_mul, Matrix.zero_apply,
        zero_mul, add_zero]
      rw [sum_over_equiv a' g, h0]
  -- the adjugate
  have h4 : M.adjugate (Sum.inl 0) (Sum.inl 0) = algebraMap (ZMod 2) K (pairValue L X Y) := by
    rw [adjugate_apply, ← h2, ← Matrix.det_submatrix_equiv_self (splitFirst s)]
    have h5 : (M.updateRow (Sum.inl 0) (Pi.single (Sum.inl 0) 1)).submatrix (splitFirst s) (splitFirst s) =
        fromBlocks (1 : Matrix Unit Unit K) 0 (Matrix.of fun u _ => M (splitFirst s (Sum.inr u)) (Sum.inl 0))
          (borderMatrix K L (fun p => (a p).val) fun u => (b u).val) := by
      ext u p
      rcases u with u | u | u <;> rcases p with p | p | p
      · simp [splitFirst]
      · simp [splitFirst, Fin.succ_ne_zero]
      · simp [splitFirst]
      · simp [splitFirst, Matrix.updateRow_ne, Fin.succ_ne_zero]
      · simp [splitFirst, hM, borderMatrix, Matrix.updateRow_ne, Fin.succ_ne_zero, a1, b1]
      · simp [splitFirst, hM, borderMatrix, Matrix.updateRow_ne, Fin.succ_ne_zero, replicateCol]
      · simp [splitFirst, Matrix.updateRow_ne]
      · simp [splitFirst, hM, borderMatrix, Matrix.updateRow_ne, replicateRow]
      · simp [splitFirst, hM, borderMatrix, Matrix.updateRow_ne]
    rw [h5, det_fromBlocks_zero₁₂, det_one, one_mul]
  have h5 : M.det * w (Sum.inl 0) = M.adjugate (Sum.inl 0) (Sum.inl 0) * θ := by
    have h6 : M.adjugate *ᵥ (M *ᵥ w) = M.det • w := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have h7 := congrFun h6 (Sum.inl 0)
    rw [h3, mulVec_single] at h7
    simpa [mul_comm] using h7.symm
  rw [h1, h4] at h5
  rw [← hθ, ← h5]
  simp only [w, Sum.elim_inl, a0]

end Solutions

end OddCrossing
