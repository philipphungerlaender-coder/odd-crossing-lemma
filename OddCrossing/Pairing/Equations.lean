import OddCrossing.Pairing.System

/-! **The linear equations for the parameters `2` and `j`**, written out for two sets of vertices of a tournament. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Rows

variable {R H K : Type} [Fintype R] [Fintype H] [Field K]

theorem system_row_inl (x : R → K) (y : H → K) (E : H → R → Prop) (i m : ℕ) (v : (H ⊕ Fin i) × Fin m → K) (κ : Fin i) (d : Fin m) :
    (systemMatrix x y E i m *ᵥ v) (Sum.inl (κ, d)) = ∑ p, y p ^ (κ : ℕ) * v (Sum.inl p, d) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [systemMatrix, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single d]
  · rw [ite_eq_left rfl]
  · intro d' _ hd'; rw [ite_eq_right hd', zero_mul]
  · intro h'; exact absurd (mem_univ _) h'

theorem system_row_inr (x : R → K) (y : H → K) (E : H → R → Prop) (i m : ℕ) (v : (H ⊕ Fin i) × Fin m → K) (u : R) (κ : Fin i) :
    (systemMatrix x y E i m *ᵥ v) (Sum.inr (u, κ)) =
      ∑ d : Fin m, x u ^ (d : ℕ) * (∑ p, (if E p u then y p ^ (κ : ℕ) * v (Sum.inl p, d) else 0) + v (Sum.inr κ, d)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [systemMatrix, Sum.elim_inl, Sum.elim_inr]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin i))), ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    by_cases hE : E p u
    · rw [ite_eq_left hE, ite_eq_left hE]; ring
    · rw [ite_eq_right hE, ite_eq_right hE]; ring
  · rw [sum_eq_single κ]
    · rw [ite_eq_left rfl, mul_one]
    · intro κ' _ hκ; rw [ite_eq_right hκ, mul_zero, zero_mul]
    · intro h'; exact absurd (mem_univ _) h'

end Rows

section Equations

variable {V K : Type} [Fintype V] [Field K] [Algebra (ZMod 2) K]

/-- **The linear equations for the pairing between two sets** `X` and `Y` with `2 + j` vertices, for the parameters `2` and `j`. The
numbers `y` of the vertices in `X` and the numbers `x` of the vertices in `Y` can be any elements of a field of characteristic two, and
they do not have to be different. If the equations have only the zero solution, then the pairing has full rank. -/
theorem pairRank_of_equations {L : V → V → Prop} (x y : V → K) {X Y : Finset V} {j : ℕ} (hj : 1 ≤ j)
    (h : ∀ (a b : V → K) (l₀ l₁ m₀ m₁ : K), ∑ v ∈ X, a v = 0 → ∑ v ∈ X, b v = 0 → ∑ v ∈ X, y v * a v = 0 → ∑ v ∈ X, y v * b v = 0 →
      (∀ u ∈ Y, ∑ v ∈ X, (if L v u then a v + x u * b v else 0) + (l₀ + x u * l₁) = 0) →
      (∀ u ∈ Y, ∑ v ∈ X, (if L v u then y v * (a v + x u * b v) else 0) + (m₀ + x u * m₁) = 0) →
      (∀ v ∈ X, a v = 0) ∧ (∀ v ∈ X, b v = 0) ∧ l₀ = 0 ∧ l₁ = 0 ∧ m₀ = 0 ∧ m₁ = 0)
    (e₁ : Fin (2 + j) ≃ {v // v ∈ X}) (e₂ : Fin (2 + j) ≃ {v // v ∈ Y}) :
    j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
  refine pairRank_of_system (fun u => x (e₂ u).val) (fun p => y (e₁ p).val) _ (by omega) (by rw [Fintype.card_fin]; try omega)
    (Fintype.card_fin _) fun v hv => ?_
  -- the vectors on the vertices
  let φ : Fin 2 → V → K := fun d w => if h : w ∈ X then v (Sum.inl (e₁.symm ⟨w, h⟩), d) else 0
  have hφ : ∀ d p, φ d (e₁ p).val = v (Sum.inl p, d) := by
    intro d p
    change (if h : (e₁ p).val ∈ X then v (Sum.inl (e₁.symm ⟨(e₁ p).val, h⟩), d) else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true (e₁ p).property), Subtype.coe_eta, e₁.symm_apply_apply]
  have rA : ∀ (κ d : Fin 2), ∑ w ∈ X, y w ^ (κ : ℕ) * φ d w = 0 := by
    intro κ d
    have h1 := congrFun hv (Sum.inl (κ, d))
    rw [system_row_inl, Pi.zero_apply] at h1
    refine Eq.trans ?_ h1
    rw [← sum_over_equiv e₁ fun w => y w ^ (κ : ℕ) * φ d w]
    exact sum_congr rfl fun p _ => by rw [hφ]
  have rB : ∀ u ∈ Y, ∀ κ : Fin 2, ∑ d : Fin 2, x u ^ (d : ℕ) *
      (∑ w ∈ X, (if L w u then y w ^ (κ : ℕ) * φ d w else 0) + v (Sum.inr κ, d)) = 0 := by
    intro u hu κ
    have h1 := congrFun hv (Sum.inr (e₂.symm ⟨u, hu⟩, κ))
    rw [system_row_inr, Pi.zero_apply, e₂.apply_symm_apply] at h1
    refine Eq.trans ?_ h1
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_over_equiv e₁ fun w => if L w u then y w ^ (κ : ℕ) * φ d w else 0]
    congr 2
    exact sum_congr rfl fun p _ => by rw [hφ]
  have hlin : ∀ (u : V) (c : V → K), ∑ w ∈ X, (if L w u then c w * (φ 0 w + x u * φ 1 w) else 0) =
      ∑ w ∈ X, (if L w u then c w * φ 0 w else 0) + x u * ∑ w ∈ X, (if L w u then c w * φ 1 w else 0) := by
    intro u c
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : L w u
    · simp only [hw, ite_true]; ring
    · simp only [hw, ite_false, mul_zero, add_zero]
  obtain ⟨z0, z1, l0, l1, m0, m1⟩ := h (φ 0) (φ 1) (v (Sum.inr 0, 0)) (v (Sum.inr 0, 1)) (v (Sum.inr 1, 0)) (v (Sum.inr 1, 1))
    (by simpa using rA 0 0) (by simpa using rA 0 1) (by simpa using rA 1 0) (by simpa using rA 1 1)
    (fun u hu => by
      have h2 := rB u hu 0
      rw [Fin.sum_univ_two] at h2
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul] at h2
      have h3 := hlin u fun _ => 1
      simp only [one_mul] at h3
      rw [h3]
      linear_combination h2)
    (fun u hu => by
      have h2 := rB u hu 1
      rw [Fin.sum_univ_two] at h2
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul] at h2
      rw [hlin u y]
      linear_combination h2)
  have hv1 : ∀ p, ∀ d : Fin 2, v (Sum.inl p, d) = 0 := fun p =>
    Fin.forall_fin_two.mpr ⟨by rw [← hφ]; exact z0 _ (e₁ p).property, by rw [← hφ]; exact z1 _ (e₁ p).property⟩
  have hv2 : ∀ κ d : Fin 2, v (Sum.inr κ, d) = 0 :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨l0, l1⟩, Fin.forall_fin_two.mpr ⟨m0, m1⟩⟩
  funext c
  rcases c with ⟨p | κ, d⟩
  · exact hv1 p d
  · exact hv2 κ d

/-- **A pairing of full rank gives a halving**: It is enough to find two disjoint sets with `2 + j` vertices. -/
theorem halvingBound_of_sets {j : ℕ} (h : ∀ L : Fin (2 * (2 + j)) → Fin (2 * (2 + j)) → Prop, IsTournament L →
    ∃ X Y : Finset (Fin (2 * (2 + j))), #X = 2 + j ∧ #Y = 2 + j ∧ Disjoint X Y ∧
      ∀ (e₁ : Fin (2 + j) ≃ {v // v ∈ X}) (e₂ : Fin (2 + j) ≃ {v // v ∈ Y}),
        j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2) : HalvingBound 2 j 0 := by
  intro L hL
  obtain ⟨X, Y, hX, hY, hXY, h1⟩ := h L hL
  let e₁ : Fin (2 + j) ≃ {v // v ∈ X} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let e₂ : Fin (2 + j) ≃ {v // v ∈ Y} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  have hφ : Function.Injective (Sum.elim (fun u => (e₂ u).val) fun p => (e₁ p).val) := by
    rintro (u | p) (w | q) hvw
    · exact congrArg _ (e₂.injective (Subtype.ext hvw))
    · have h2 : (e₂ u).val = (e₁ q).val := hvw
      exact absurd (e₂ u).property (disjoint_left.mp hXY (h2 ▸ (e₁ q).property))
    · have h2 : (e₁ p).val = (e₂ w).val := hvw
      exact absurd (e₂ w).property (disjoint_left.mp hXY (h2 ▸ (e₁ p).property))
    · exact congrArg _ (e₁.injective (Subtype.ext hvw))
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hφ, by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring⟩), ?_⟩
  rw [add_zero, mul_comm]
  exact_mod_cast h1 e₁ e₂

end Equations

end OddCrossing
