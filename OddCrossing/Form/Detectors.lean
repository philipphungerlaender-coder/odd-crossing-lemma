import OddCrossing.Form.One

/-! The first cases of the local form: the two degrees are equal, or one of them is at most one. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace OddCrossing

theorem detector_iff {d α β : ℕ} : Detector d α β ↔ ∀ L : Fin d → Fin d → Prop, IsTournament L →
    radical (var : Fin d → RatFun (Fin d)) L (α + 1) (β + 1) = ⊥ := by
  constructor
  · intro h L hL
    rw [Submodule.eq_bot_iff]
    exact fun P hP => h L hL P hP
  · intro h L hL P hP
    have h1 : P ∈ radical (var : Fin d → RatFun (Fin d)) L (α + 1) (β + 1) := hP
    rw [h L hL] at h1
    exact (Submodule.mem_bot _).mp h1

/-- The form in which the transfer theorem uses it. -/
theorem radical_of_detector {d q : ℕ} (hq : 1 ≤ q) (hd : q + 2 ≤ d) (h : Detector d (q - 1) (d - q - 2)) :
    ∀ L : Fin d → Fin d → Prop, IsTournament L → radical (var : Fin d → RatFun (Fin d)) L q (d - q - 1) = ⊥ := by
  have h2 := detector_iff.mp h
  rwa [show q - 1 + 1 = q by omega, show d - q - 2 + 1 = d - q - 1 by omega] at h2

theorem localForm_transpose {K ι : Type} [Field K] [Fintype ι] (x : ι → K) (L : ι → ι → Prop) {m n : ℕ}
    (P Q : Fin m → Fin n → K) :
    localForm x (fun i j => L j i) (fun b a => P a b) (fun b a => Q a b) = -localForm x L P Q := by
  have h : ∀ (P : Fin m → Fin n → K) u v, value (fun b a => P a b) u v = value P v u := by
    intro P u v
    unfold value
    rw [sum_comm]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  unfold localForm
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro j _
  rw [h, h]
  by_cases h1 : i = j
  · subst h1; simp
  · have h2 : j ≠ i := fun h' => h1 h'.symm
    by_cases h3 : L i j
    · simp only [h1, h2, h3, ne_eq, not_false_iff, and_self, ite_true]; ring
    · simp [h3]

/-- The local form does not depend on the order of the two degrees. -/
theorem detector_symm {d α β : ℕ} (h : Detector d α β) : Detector d β α := by
  intro L hL P hP
  have h1 : (fun a b => P b a) = (0 : Fin (α + 1) → Fin (β + 1) → RatFun (Fin d)) := by
    apply h (fun i j => L j i) (fun i j hij => hL j i hij.symm)
    intro Q
    rw [localForm_transpose var L P fun b a => Q a b, hP, neg_zero]
  funext b a
  exact congrFun (congrFun h1 a) b

/-- **The two degrees are equal.** -/
theorem detector_balanced {d α : ℕ} (hd : d = 2 * α + 3) : Detector d α α := by
  rw [detector_iff]
  intro L hL
  exact radical_balanced exists_der var_injective hL le_rfl (Nat.le_succ α) (by rw [Fintype.card_fin]; omega)

/-- The smaller degree is zero. -/
theorem detector_zero (α : ℕ) : Detector (α + 0 + 3) α 0 := by
  rw [detector_iff]
  intro L hL
  exact radical_zero exists_der var_injective hL (by rw [Fintype.card_fin])

/-- The smaller degree is one. -/
theorem detector_one (α : ℕ) : Detector (α + 1 + 3) α 1 := by
  rw [detector_iff]
  intro L hL
  exact radical_one exists_der var_injective hL (by rw [Fintype.card_fin])

/-- The smaller degree is at most one. -/
theorem detector_small {d α β : ℕ} (hd : d = α + β + 3) (h : α ≤ 1 ∨ β ≤ 1) : Detector d α β := by
  subst hd
  rcases h with h | h
  · apply detector_symm
    rw [show α + β + 3 = β + α + 3 by omega]
    interval_cases α
    · exact detector_zero β
    · exact detector_one β
  · interval_cases β
    · exact detector_zero α
    · exact detector_one α

end OddCrossing
