import OddCrossing.Pairing.Equations

/-! Two rules for a pairing of full rank. The vertices of one set get the numbers `0` and `1`, and so do the vertices of the other
set. Then the system of linear equations splits into four systems over the field with two elements, one for every pair of classes.
In the first rule there are only the four classes. In the second rule there is one more vertex in each of the two sets, and it gets a
third number. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section FourClasses

variable {V K : Type} [Fintype V] [Field K] [Algebra (ZMod 2) K] {L : V → V → Prop}

/-- One of the two halves of the equations for four classes. The vertices of the class `Y` have the number `ξ`. -/
theorem goodCycle_half (hL : IsTournament L) {s : ℕ} {X₀ X₂ Y : Finset V} (h02 : Disjoint X₀ X₂) (h0 : Disjoint X₀ Y)
    (h2 : Disjoint X₂ Y) (c0 : #X₀ = s) (c2 : #X₂ = s) (cY : #Y = s) (p0 : pairValue L X₀ Y = 1) (p2 : pairValue L X₂ Y = 1)
    {y f : V → K} (y0 : ∀ v ∈ X₀, y v = 0) (y2 : ∀ v ∈ X₂, y v = 1) (hf : ∑ v ∈ X₀ ∪ X₂, f v = 0)
    (hyf : ∑ v ∈ X₀ ∪ X₂, y v * f v = 0) {l m : K} (hl : ∀ u ∈ Y, ∑ v ∈ X₀ ∪ X₂, (if L v u then f v else 0) + l = 0)
    (hm : ∀ u ∈ Y, ∑ v ∈ X₀ ∪ X₂, (if L v u then y v * f v else 0) + m = 0) :
    (∀ v ∈ X₀ ∪ X₂, f v = 0) ∧ l = 0 ∧ m = 0 := by
  -- the numbers separate the two classes
  have h3 : ∀ g : V → K, ∑ v ∈ X₀ ∪ X₂, y v * g v = ∑ v ∈ X₂, g v := fun g => by
    rw [sum_union h02, sum_eq_zero fun v hv => by rw [y0 v hv, zero_mul], zero_add]
    exact sum_congr rfl fun v hv => by rw [y2 v hv, one_mul]
  have h4 : ∀ u, ∑ v ∈ X₀ ∪ X₂, (if L v u then y v * f v else 0) = ∑ v ∈ X₂, if L v u then f v else 0 := fun u => by
    rw [← h3]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have h5 : ∑ v ∈ X₂, f v = 0 := (h3 f).symm.trans hyf
  have h6 : ∑ v ∈ X₀, f v = 0 := by rwa [sum_union h02, h5, add_zero] at hf
  have h7 := zero_of_pairValue hL h2 c2 cY p2 h5 (c := -m) fun u hu => by
    have h8 := hm u hu
    rw [h4] at h8
    exact eq_neg_of_add_eq_zero_left h8
  have h8 := zero_of_pairValue hL h0 c0 cY p0 h6 (c := m - l) fun u hu => by
    have h9 := hl u hu
    have h10 := hm u hu
    rw [h4] at h10
    rw [sum_union h02] at h9
    linear_combination h9 - h10
  have h9 : m = 0 := neg_eq_zero.mp h7.2
  refine ⟨fun v hv => ?_, by linear_combination h9 - h8.2, h9⟩
  rcases mem_union.mp hv with hv | hv
  · exact h8.1 v hv
  · exact h7.1 v hv

/-- **The first rule**: If the four values in the cycle of the classes `X₀`, `X₁`, `X₂`, `X₃` are one, then the pairing between
`X₀ ∪ X₂` and `X₁ ∪ X₃` has full rank. -/
theorem pairRank_of_goodCycle (hL : IsTournament L) {s j : ℕ} (hj : 1 ≤ j) {X₀ X₁ X₂ X₃ : Finset V}
    (hX : FourClasses s X₀ X₁ X₂ X₃) (p01 : pairValue L X₀ X₁ = 1) (p12 : pairValue L X₁ X₂ = 1) (p23 : pairValue L X₂ X₃ = 1)
    (p30 : pairValue L X₃ X₀ = 1) (e₁ : Fin (2 + j) ≃ {v // v ∈ X₀ ∪ X₂}) (e₂ : Fin (2 + j) ≃ {v // v ∈ X₁ ∪ X₃}) :
    j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := hX
  refine pairRank_of_equations (K := ZMod 2) (fun u => if u ∈ X₁ then 0 else 1) (fun v => if v ∈ X₀ then 0 else 1) hj
    (fun a b l₀ l₁ m₀ m₁ ha hb hya hyb hl hm => ?_) e₁ e₂
  have y0 : ∀ v ∈ X₀, (if v ∈ X₀ then (0 : ZMod 2) else 1) = 0 := fun v hv => ite_eq_left hv
  have y2 : ∀ v ∈ X₂, (if v ∈ X₀ then (0 : ZMod 2) else 1) = 1 := fun v hv => ite_eq_right (disjoint_right.mp d02 hv)
  have x1 : ∀ u ∈ X₁, (if u ∈ X₁ then (0 : ZMod 2) else 1) = 0 := fun u hu => ite_eq_left hu
  have x3 : ∀ u ∈ X₃, (if u ∈ X₁ then (0 : ZMod 2) else 1) = 1 := fun u hu => ite_eq_right (disjoint_right.mp d13 hu)
  -- the solutions for the numbers zero and one
  have h1 : ∀ ξ : ZMod 2, ∑ v ∈ X₀ ∪ X₂, (a v + ξ * b v) = 0 := fun ξ => by
    rw [sum_add_distrib, ← mul_sum, ha, hb, mul_zero, add_zero]
  have h2 : ∀ ξ : ZMod 2, ∑ v ∈ X₀ ∪ X₂, (if v ∈ X₀ then (0 : ZMod 2) else 1) * (a v + ξ * b v) = 0 := fun ξ => by
    have h3 : ∀ v, (if v ∈ X₀ then (0 : ZMod 2) else 1) * (a v + ξ * b v) =
        (if v ∈ X₀ then (0 : ZMod 2) else 1) * a v + ξ * ((if v ∈ X₀ then (0 : ZMod 2) else 1) * b v) := fun v => by ring
    rw [sum_congr rfl fun v _ => h3 v, sum_add_distrib, ← mul_sum, hya, hyb, mul_zero, add_zero]
  obtain ⟨z0, l0, m0⟩ := goodCycle_half hL d02 d01 d12.symm c0 c2 c1 p01 ((pairValue_comm _ _ _).trans p12) y0 y2 (h1 0) (h2 0)
    (l := l₀ + 0 * l₁) (m := m₀ + 0 * m₁) (fun u hu => by have h3 := hl u (mem_union_left _ hu); rwa [x1 u hu] at h3)
    fun u hu => by have h3 := hm u (mem_union_left _ hu); rwa [x1 u hu] at h3
  obtain ⟨z1, l1, m1⟩ := goodCycle_half hL d02 d03 d23 c0 c2 c3 ((pairValue_comm _ _ _).trans p30) p23 y0 y2 (h1 1) (h2 1)
    (l := l₀ + 1 * l₁) (m := m₀ + 1 * m₁) (fun u hu => by have h3 := hl u (mem_union_right _ hu); rwa [x3 u hu] at h3)
    fun u hu => by have h3 := hm u (mem_union_right _ hu); rwa [x3 u hu] at h3
  refine ⟨fun v hv => ?_, fun v hv => ?_, by linear_combination l0, by linear_combination l1 - l0, by linear_combination m0,
    by linear_combination m1 - m0⟩
  · linear_combination z0 v hv
  · linear_combination z1 v hv - z0 v hv

/-- **Both sets for the first rule.** -/
theorem exists_sets_of_goodCycle (hL : IsTournament L) {s j : ℕ} (hj : 2 + j = 2 * s) (hj1 : 1 ≤ j) {X₀ X₁ X₂ X₃ : Finset V}
    (hX : FourClasses s X₀ X₁ X₂ X₃) (p01 : pairValue L X₀ X₁ = 1) (p12 : pairValue L X₁ X₂ = 1) (p23 : pairValue L X₂ X₃ = 1)
    (p30 : pairValue L X₃ X₀ = 1) : ∃ X Y : Finset V, #X = 2 + j ∧ #Y = 2 + j ∧ Disjoint X Y ∧
      ∀ (e₁ : Fin (2 + j) ≃ {v // v ∈ X}) (e₂ : Fin (2 + j) ≃ {v // v ∈ Y}),
        j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
  have hX' := hX
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := hX'
  refine ⟨X₀ ∪ X₂, X₁ ∪ X₃, ?_, ?_, ?_, pairRank_of_goodCycle hL hj1 hX p01 p12 p23 p30⟩
  · rw [card_union_of_disjoint d02, c0, c2, hj]; ring
  · rw [card_union_of_disjoint d13, c1, c3, hj]; ring
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨d01, d03⟩, d12.symm, d23⟩

end FourClasses

section Scalar

variable {K : Type} [Field K]

/-- The equations at the two additional vertices. -/
theorem ruleQ_scalar {t P S b01 b23 B03 B21 e01 e03 e21 e23 : K} (ht : t ≠ 0) (ht1 : 1 - t ≠ 0) (h1 : (1 - t) * P = b01 * e01)
    (h2 : t * S = b23 * e23) (h3 : B03 * ((1 - t) * S) = e03) (h4 : B21 * (t * P) = e21) (h5 : (1 - t) * e01 + t * e03 = 0)
    (h6 : (1 - t) * e21 + t * e23 = 0) (h7 : B03 * B21 * b01 * b23 = 0) :
    P = 0 ∧ S = 0 ∧ e01 = 0 ∧ e03 = 0 ∧ e21 = 0 ∧ e23 = 0 := by
  have h8 : e01 = -(t * B03 * S) := by
    apply mul_left_cancel₀ ht1
    rw [← h3] at h5
    linear_combination h5
  have h9 : e23 = -((1 - t) * B21 * P) := by
    apply mul_left_cancel₀ ht
    rw [← h4] at h6
    linear_combination h6
  have h10 : (1 - t) * P = 0 := by
    have h11 : (1 - t) * P = -(b01 * B03) * (t * S) := by rw [h1, h8]; ring
    rw [h11, h2, h9]
    linear_combination (1 - t) * P * h7
  have hP : P = 0 := (mul_eq_zero.mp h10).resolve_left ht1
  have hS : S = 0 := by
    rw [h9, hP] at h2
    simp only [mul_zero, neg_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left ht
  refine ⟨hP, hS, ?_, ?_, ?_, ?_⟩
  · rw [h8, hS, mul_zero, neg_zero]
  · rw [← h3, hS]; ring
  · rw [← h4, hP]; ring
  · rw [h9, hP, mul_zero, neg_zero]

end Scalar

section Kernel

variable {V K : Type} [Fintype V] [Field K] [Algebra (ZMod 2) K] {L : V → V → Prop}

/-- The numbers of the vertices in the first half. -/
def firstNumber (X₀ : Finset V) (k₁ : V) (t : K) (w : V) : K := if w = k₁ then t else if w ∈ X₀ then 0 else 1

/-- The part of a sum that belongs to the second class. -/
theorem sum_second {X₀ X₂ : Finset V} {k₁ : V} (h02 : Disjoint X₀ X₂) (h0 : k₁ ∉ X₀) (h2 : k₁ ∉ X₂) (t : K) (F : V → K) :
    ∑ v ∈ insert k₁ X₂, (if v = k₁ then t * F v else F v) = ∑ w ∈ insert k₁ (X₀ ∪ X₂), firstNumber X₀ k₁ t w * F w := by
  rw [sum_insert h2, sum_insert (by rw [mem_union, not_or]; exact ⟨h0, h2⟩), sum_union h02]
  have hn0 : ∀ w ∈ X₀, w ≠ k₁ := fun w hw h => h0 (h ▸ hw)
  have hn2 : ∀ w ∈ X₂, w ≠ k₁ := fun w hw h => h2 (h ▸ hw)
  have h3 : ∑ w ∈ X₀, firstNumber X₀ k₁ t w * F w = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [firstNumber, ite_eq_right (hn0 w hw), ite_eq_left hw, zero_mul]
  have h4 : ∑ w ∈ X₂, firstNumber X₀ k₁ t w * F w = ∑ v ∈ X₂, (if v = k₁ then t * F v else F v) := by
    refine sum_congr rfl fun w hw => ?_
    rw [firstNumber, ite_eq_right (hn2 w hw), ite_eq_right (disjoint_right.mp h02 hw), one_mul, ite_eq_right (hn2 w hw)]
  rw [h3, h4, zero_add, ite_eq_left rfl, firstNumber, ite_eq_left rfl]

/-- The part of a sum that belongs to the first class. -/
theorem sum_first {X₀ X₂ : Finset V} {k₁ : V} (h02 : Disjoint X₀ X₂) (h0 : k₁ ∉ X₀) (h2 : k₁ ∉ X₂) (t : K) (F : V → K) :
    ∑ v ∈ insert k₁ X₀, (if v = k₁ then (1 - t) * F v else F v) =
      ∑ w ∈ insert k₁ (X₀ ∪ X₂), F w - ∑ w ∈ insert k₁ (X₀ ∪ X₂), firstNumber X₀ k₁ t w * F w := by
  rw [← sum_sub_distrib, sum_insert h0, sum_insert (by rw [mem_union, not_or]; exact ⟨h0, h2⟩), sum_union h02]
  have hn0 : ∀ w ∈ X₀, w ≠ k₁ := fun w hw h => h0 (h ▸ hw)
  have hn2 : ∀ w ∈ X₂, w ≠ k₁ := fun w hw h => h2 (h ▸ hw)
  have h3 : ∑ w ∈ X₂, (F w - firstNumber X₀ k₁ t w * F w) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [firstNumber, ite_eq_right (hn2 w hw), ite_eq_right (disjoint_right.mp h02 hw), one_mul, sub_self]
  have h4 : ∑ w ∈ X₀, (F w - firstNumber X₀ k₁ t w * F w) = ∑ v ∈ X₀, (if v = k₁ then (1 - t) * F v else F v) := by
    refine sum_congr rfl fun w hw => ?_
    rw [firstNumber, ite_eq_right (hn0 w hw), ite_eq_left hw, zero_mul, sub_zero, ite_eq_right (hn0 w hw)]
  rw [h3, h4, add_zero, ite_eq_left rfl, firstNumber, ite_eq_left rfl]
  ring

/-- **The system has only the zero solution** if the first product of the rule Q is one and the second product is zero. -/
theorem ruleQ_kernel (hL : IsTournament L) {s : ℕ} {X₀ X₁ X₂ X₃ : Finset V} {k₁ k₂ : V} (hX : FourClasses s X₀ X₁ X₂ X₃)
    (hk : k₁ ≠ k₂) (a0 : k₁ ∉ X₀) (a1 : k₁ ∉ X₁) (a2 : k₁ ∉ X₂) (a3 : k₁ ∉ X₃) (b0 : k₂ ∉ X₀) (b1 : k₂ ∉ X₁) (b2 : k₂ ∉ X₂)
    (b3 : k₂ ∉ X₃) (p01 : pairValue L (insert k₁ X₀) (insert k₂ X₁) = 1) (p23 : pairValue L (insert k₁ X₂) (insert k₂ X₃) = 1)
    (q03 : pairValue L X₀ X₃ = 1) (q21 : pairValue L X₂ X₁ = 1) (h0 : pairValue L (insert k₁ X₀) (insert k₂ X₃) *
      pairValue L (insert k₁ X₂) (insert k₂ X₁) * pairValue L X₀ X₁ * pairValue L X₂ X₃ = 0) {t : K} (ht : t ≠ 0) (ht1 : 1 - t ≠ 0)
    {φ₀ φ₁ : V → K} {l₀ l₁ m₀ m₁ : K} {H : Finset V} (hH : H = insert k₁ (X₀ ∪ X₂))
    (hA0 : ∀ ξ : K, ∑ w ∈ H, (φ₀ w + ξ * φ₁ w) = 0)
    (hA1 : ∀ ξ : K, ∑ w ∈ H, firstNumber X₀ k₁ t w * (φ₀ w + ξ * φ₁ w) = 0)
    (hB0 : ∀ u ξ, (u ∈ X₁ ∧ ξ = 0) ∨ (u ∈ X₃ ∧ ξ = 1) ∨ (u = k₂ ∧ ξ = t) →
      ∑ w ∈ H, (if L w u then φ₀ w + ξ * φ₁ w else 0) + (l₀ + ξ * l₁) = 0)
    (hB1 : ∀ u ξ, (u ∈ X₁ ∧ ξ = 0) ∨ (u ∈ X₃ ∧ ξ = 1) ∨ (u = k₂ ∧ ξ = t) →
      ∑ w ∈ H, (if L w u then firstNumber X₀ k₁ t w * (φ₀ w + ξ * φ₁ w) else 0) + (m₀ + ξ * m₁) = 0) :
    (∀ w ∈ H, φ₀ w = 0) ∧ (∀ w ∈ H, φ₁ w = 0) ∧ l₀ = 0 ∧ l₁ = 0 ∧ m₀ = 0 ∧ m₁ = 0 := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := hX
  subst hH
  -- the two parts of a solution
  let g₀ : K → V → K := fun ξ v => if v = k₁ then (1 - t) * (φ₀ v + ξ * φ₁ v) else φ₀ v + ξ * φ₁ v
  let g₂ : K → V → K := fun ξ v => if v = k₁ then t * (φ₀ v + ξ * φ₁ v) else φ₀ v + ξ * φ₁ v
  have hif : ∀ (P : Prop) (v : V) (r a : K), (if P then (if v = k₁ then r * a else a) else 0) =
      if v = k₁ then r * (if P then a else 0) else (if P then a else 0) := by
    intro P v r a
    by_cases hP : P <;> by_cases hv : v = k₁ <;> simp [hP, hv]
  have hmul : ∀ (P : Prop) (r a : K), (if P then r * a else 0) = r * (if P then a else 0) := by
    intro P r a; by_cases hP : P <;> simp [hP]
  have g₀0 : ∀ ξ, ∑ v ∈ insert k₁ X₀, g₀ ξ v = 0 := by
    intro ξ
    rw [sum_first d02 a0 a2 t fun v => φ₀ v + ξ * φ₁ v, hA0, hA1, sub_zero]
  have g₂0 : ∀ ξ, ∑ v ∈ insert k₁ X₂, g₂ ξ v = 0 := by
    intro ξ
    rw [sum_second d02 a0 a2 t fun v => φ₀ v + ξ * φ₁ v, hA1]
  have s₂ : ∀ ξ u, ∑ v ∈ insert k₁ X₂, (if L v u then g₂ ξ v else 0) =
      ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w u then firstNumber X₀ k₁ t w * (φ₀ w + ξ * φ₁ w) else 0) := by
    intro ξ u
    simp only [g₂, hif, hmul]
    exact sum_second d02 a0 a2 t fun v => if L v u then φ₀ v + ξ * φ₁ v else 0
  have s₀ : ∀ ξ u, ∑ v ∈ insert k₁ X₀, (if L v u then g₀ ξ v else 0) =
      ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w u then φ₀ w + ξ * φ₁ w else 0) -
        ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w u then firstNumber X₀ k₁ t w * (φ₀ w + ξ * φ₁ w) else 0) := by
    intro ξ u
    simp only [g₀, hif, hmul]
    exact sum_first d02 a0 a2 t fun v => if L v u then φ₀ v + ξ * φ₁ v else 0
  -- the constants
  let c₂ : K → K := fun ξ => -(m₀ + ξ * m₁)
  let c₀ : K → K := fun ξ => m₀ + ξ * m₁ - (l₀ + ξ * l₁)
  have r₂ : ∀ u ξ, (u ∈ X₁ ∧ ξ = 0) ∨ (u ∈ X₃ ∧ ξ = 1) ∨ (u = k₂ ∧ ξ = t) →
      ∑ v ∈ insert k₁ X₂, (if L v u then g₂ ξ v else 0) = c₂ ξ := by
    intro u ξ hu
    rw [s₂]
    linear_combination hB1 u ξ hu
  have r₀ : ∀ u ξ, (u ∈ X₁ ∧ ξ = 0) ∨ (u ∈ X₃ ∧ ξ = 1) ∨ (u = k₂ ∧ ξ = t) →
      ∑ v ∈ insert k₁ X₀, (if L v u then g₀ ξ v else 0) = c₀ ξ := by
    intro u ξ hu
    rw [s₀]
    linear_combination hB0 u ξ hu - hB1 u ξ hu
  -- the values at the additional vertex
  let e₂ : K → K := fun ξ => ∑ v ∈ insert k₁ X₂, (if L v k₂ then g₂ ξ v else 0) - c₂ ξ
  let e₀ : K → K := fun ξ => ∑ v ∈ insert k₁ X₀, (if L v k₂ then g₀ ξ v else 0) - c₀ ξ
  have hlin : ∀ (y : V → K) (ξ : K), ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then y w * (φ₀ w + ξ * φ₁ w) else 0) =
      ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then y w * φ₀ w else 0) +
        ξ * ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then y w * φ₁ w else 0) := by
    intro y ξ
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : L w k₂
    · simp only [hw, ite_true]; ring
    · simp only [hw, ite_false, mul_zero, add_zero]
  have hlin1 : ∀ ξ : K, ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then φ₀ w + ξ * φ₁ w else 0) =
      ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then φ₀ w else 0) +
        ξ * ∑ w ∈ insert k₁ (X₀ ∪ X₂), (if L w k₂ then φ₁ w else 0) := by
    intro ξ
    have h1 := hlin (fun _ => 1) ξ
    simpa only [one_mul] using h1
  have e₂t : (1 - t) * e₂ 0 + t * e₂ 1 = 0 := by
    have h1 : e₂ t = 0 := sub_eq_zero.mpr (r₂ k₂ t (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    refine Eq.trans ?_ h1
    simp only [e₂, c₂, s₂, hlin]
    ring
  have e₀t : (1 - t) * e₀ 0 + t * e₀ 1 = 0 := by
    have h1 : e₀ t = 0 := sub_eq_zero.mpr (r₀ k₂ t (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    refine Eq.trans ?_ h1
    simp only [e₀, c₀, s₀, hlin, hlin1]
    ring
  -- Cramer's rule for the four pairs
  have hdis : ∀ {X Y : Finset V}, Disjoint X Y → k₁ ∉ Y → k₂ ∉ X → Disjoint (insert k₁ X) (insert k₂ Y) := by
    intro X Y h1 h2 h3
    rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
    exact ⟨⟨hk, h2⟩, h3, h1⟩
  have g₀k : ∀ ξ, g₀ ξ k₁ = (1 - t) * (φ₀ k₁ + ξ * φ₁ k₁) := fun ξ => ite_eq_left rfl
  have g₂k : ∀ ξ, g₂ ξ k₁ = t * (φ₀ k₁ + ξ * φ₁ k₁) := fun ξ => ite_eq_left rfl
  have q1 := pairValue_mul hL a0 b1 (hdis d01 a1 b0) c0 c1 (g₀0 0) (c := c₀ 0) fun u hu => r₀ u 0 (Or.inl ⟨hu, rfl⟩)
  have q2 := pairValue_mul hL a2 b3 (hdis d23 a3 b2) c2 c3 (g₂0 1) (c := c₂ 1) fun u hu => r₂ u 1 (Or.inr (Or.inl ⟨hu, rfl⟩))
  have q3 := pairValue_mul hL a0 b3 (hdis d03 a3 b0) c0 c3 (g₀0 1) (c := c₀ 1) fun u hu => r₀ u 1 (Or.inr (Or.inl ⟨hu, rfl⟩))
  have q4 := pairValue_mul hL a2 b1 (hdis d12.symm a1 b2) c2 c1 (g₂0 0) (c := c₂ 0) fun u hu => r₂ u 0 (Or.inl ⟨hu, rfl⟩)
  rw [p01, map_one, one_mul, g₀k] at q1
  rw [p23, map_one, one_mul, g₂k] at q2
  rw [q03, map_one, one_mul, g₀k] at q3
  rw [q21, map_one, one_mul, g₂k] at q4
  have h7 := congrArg (algebraMap (ZMod 2) K) h0
  rw [map_mul, map_mul, map_mul, map_zero] at h7
  obtain ⟨hP, hS, e1, e3, e4, e2⟩ := ruleQ_scalar ht ht1 q1 q2 q3 q4 e₀t e₂t h7
  -- all parts are zero
  have z1 := zero_of_pairValue hL (hdis d01 a1 b0) (card_insert_of_notMem a0) (by rw [card_insert_of_notMem b1, c1, c0]) p01 (g₀0 0)
    (c := c₀ 0) fun u hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact sub_eq_zero.mp e1
      · exact r₀ u 0 (Or.inl ⟨hu, rfl⟩)
  have z2 := zero_of_pairValue hL (hdis d23 a3 b2) (card_insert_of_notMem a2) (by rw [card_insert_of_notMem b3, c3, c2]) p23 (g₂0 1)
    (c := c₂ 1) fun u hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact sub_eq_zero.mp e2
      · exact r₂ u 1 (Or.inr (Or.inl ⟨hu, rfl⟩))
  have g₀1 : g₀ 1 k₁ = 0 := by rw [g₀k, hS, mul_zero]
  have g₂1 : g₂ 0 k₁ = 0 := by rw [g₂k, hP, mul_zero]
  have z3 := zero_of_pairValue hL d03 c0 c3 q03 (g := g₀ 1) (by
      have h1 := g₀0 1
      rwa [sum_insert a0, g₀1, zero_add] at h1) (c := c₀ 1) fun u hu => by
      have h1 := r₀ u 1 (Or.inr (Or.inl ⟨hu, rfl⟩))
      rwa [sum_insert a0, g₀1, ite_self, zero_add] at h1
  have z4 := zero_of_pairValue hL d12.symm c2 c1 q21 (g := g₂ 0) (by
      have h1 := g₂0 0
      rwa [sum_insert a2, g₂1, zero_add] at h1) (c := c₂ 0) fun u hu => by
      have h1 := r₂ u 0 (Or.inl ⟨hu, rfl⟩)
      rwa [sum_insert a2, g₂1, ite_self, zero_add] at h1
  have hn0 : ∀ w ∈ X₀, w ≠ k₁ := fun w hw h => a0 (h ▸ hw)
  have hn2 : ∀ w ∈ X₂, w ≠ k₁ := fun w hw h => a2 (h ▸ hw)
  have k0 : ∀ w ∈ insert k₁ (X₀ ∪ X₂), φ₀ w + 0 * φ₁ w = 0 := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hP
    · rcases mem_union.mp hw with hw | hw
      · have h1 := z1.1 w (mem_insert_of_mem hw)
        change (if w = k₁ then _ else _) = _ at h1
        rwa [ite_eq_right (hn0 w hw)] at h1
      · have h1 := z4.1 w hw
        change (if w = k₁ then _ else _) = _ at h1
        rwa [ite_eq_right (hn2 w hw)] at h1
  have k1 : ∀ w ∈ insert k₁ (X₀ ∪ X₂), φ₀ w + 1 * φ₁ w = 0 := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hS
    · rcases mem_union.mp hw with hw | hw
      · have h1 := z3.1 w hw
        change (if w = k₁ then _ else _) = _ at h1
        rwa [ite_eq_right (hn0 w hw)] at h1
      · have h1 := z2.1 w (mem_insert_of_mem hw)
        change (if w = k₁ then _ else _) = _ at h1
        rwa [ite_eq_right (hn2 w hw)] at h1
  have v1 : m₀ + 0 * m₁ - (l₀ + 0 * l₁) = 0 := z1.2
  have v2 : -(m₀ + 1 * m₁) = 0 := z2.2
  have v3 : m₀ + 1 * m₁ - (l₀ + 1 * l₁) = 0 := z3.2
  have v4 : -(m₀ + 0 * m₁) = 0 := z4.2
  have hm₀ : m₀ = 0 := by linear_combination -v4
  have hm₁ : m₁ = 0 := by linear_combination -v2 - hm₀
  have hl₀ : l₀ = 0 := by linear_combination hm₀ - v1
  have hl₁ : l₁ = 0 := by linear_combination hm₀ + hm₁ - v3 - hl₀
  refine ⟨fun w hw => ?_, fun w hw => ?_, hl₀, hl₁, hm₀, hm₁⟩
  · linear_combination k0 w hw
  · linear_combination k1 w hw - k0 w hw

end Kernel

/-- There is a field of characteristic two with a third number. -/
theorem exists_third_number : ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (t : K), t ≠ 0 ∧ 1 - t ≠ 0 := by
  have : Infinite (PointField (ZMod 2) Unit) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial Unit (ZMod 2)) (PointField (ZMod 2) Unit))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PointField (ZMod 2) Unit))
  rw [mem_insert, mem_singleton, not_or] at ht
  exact ⟨PointField (ZMod 2) Unit, inferInstance, inferInstance, t, ht.1, sub_ne_zero.mpr (Ne.symm ht.2)⟩

/-- **The second rule**, if the first product is one and the second product is zero: the pairing between `X₀ ∪ X₂` with the vertex `k₁` and
`X₁ ∪ X₃` with the vertex `k₂` has full rank. -/
theorem pairRank_of_ruleQ {V : Type} [Fintype V] {L : V → V → Prop} (hL : IsTournament L) {s j : ℕ} (hj : 1 ≤ j)
    {X₀ X₁ X₂ X₃ : Finset V} {k₁ k₂ : V} (hX : FourClasses s X₀ X₁ X₂ X₃) (hk : k₁ ≠ k₂) (a0 : k₁ ∉ X₀) (a1 : k₁ ∉ X₁) (a2 : k₁ ∉ X₂)
    (a3 : k₁ ∉ X₃) (b0 : k₂ ∉ X₀) (b1 : k₂ ∉ X₁) (b2 : k₂ ∉ X₂) (b3 : k₂ ∉ X₃)
    (p01 : pairValue L (insert k₁ X₀) (insert k₂ X₁) = 1) (p23 : pairValue L (insert k₁ X₂) (insert k₂ X₃) = 1)
    (q03 : pairValue L X₀ X₃ = 1) (q21 : pairValue L X₂ X₁ = 1) (h0 : pairValue L (insert k₁ X₀) (insert k₂ X₃) *
      pairValue L (insert k₁ X₂) (insert k₂ X₁) * pairValue L X₀ X₁ * pairValue L X₂ X₃ = 0)
    (e₁ : Fin (2 + j) ≃ {v // v ∈ insert k₁ (X₀ ∪ X₂)}) (e₂ : Fin (2 + j) ≃ {v // v ∈ insert k₂ (X₁ ∪ X₃)}) :
    j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
  obtain ⟨K, _, _, t, ht, ht1⟩ := exists_third_number
  have hX' := hX
  obtain ⟨-, -, -, -, -, -, -, -, d13, -⟩ := hX'
  refine pairRank_of_equations (K := K) (firstNumber X₁ k₂ t) (firstNumber X₀ k₁ t) hj
    (fun a b l₀ l₁ m₀ m₁ ha hb hya hyb hl hm => ?_) e₁ e₂
  have hx1 : ∀ u ∈ X₁, firstNumber X₁ k₂ t u = 0 := by
    intro u hu
    have h1 : u ≠ k₂ := fun h => b1 (h ▸ hu)
    rw [firstNumber, ite_eq_right h1, ite_eq_left hu]
  have hx3 : ∀ u ∈ X₃, firstNumber X₁ k₂ t u = 1 := by
    intro u hu
    have h1 : u ≠ k₂ := fun h => b3 (h ▸ hu)
    rw [firstNumber, ite_eq_right h1, ite_eq_right (disjoint_right.mp d13 hu)]
  have hx2 : firstNumber X₁ k₂ t k₂ = t := by rw [firstNumber, ite_eq_left rfl]
  have hcase : ∀ u (ξ : K), (u ∈ X₁ ∧ ξ = 0) ∨ (u ∈ X₃ ∧ ξ = 1) ∨ (u = k₂ ∧ ξ = t) →
      u ∈ insert k₂ (X₁ ∪ X₃) ∧ ξ = firstNumber X₁ k₂ t u := by
    rintro u ξ (⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨mem_insert_of_mem (mem_union_left _ hu), (hx1 u hu).symm⟩
    · exact ⟨mem_insert_of_mem (mem_union_right _ hu), (hx3 u hu).symm⟩
    · exact ⟨mem_insert_self _ _, hx2.symm⟩
  refine ruleQ_kernel hL hX hk a0 a1 a2 a3 b0 b1 b2 b3 p01 p23 q03 q21 h0 ht ht1 rfl (fun ξ => ?_) (fun ξ => ?_) (fun u ξ hu => ?_)
    fun u ξ hu => ?_
  · rw [sum_add_distrib, ← mul_sum, ha, hb, mul_zero, add_zero]
  · have h1 : ∀ w, firstNumber X₀ k₁ t w * (a w + ξ * b w) = firstNumber X₀ k₁ t w * a w + ξ * (firstNumber X₀ k₁ t w * b w) :=
      fun w => by ring
    rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, ← mul_sum, hya, hyb, mul_zero, add_zero]
  · obtain ⟨hu', rfl⟩ := hcase u ξ hu
    exact hl u hu'
  · obtain ⟨hu', rfl⟩ := hcase u ξ hu
    exact hm u hu'

/-- **Both sets for the second rule**: If the value of the rule Q is one, then one of the two products is one and the other is zero. So one
of the two orders of the classes gives a pairing of full rank. -/
theorem exists_sets_of_ruleQ {V : Type} [Fintype V] {L : V → V → Prop} (hL : IsTournament L) {s j : ℕ} (hj : 2 + j = 2 * s + 1)
    (hj1 : 1 ≤ j) {X₀ X₁ X₂ X₃ : Finset V} {k₁ k₂ : V} (hX : FourClasses s X₀ X₁ X₂ X₃) (hk : k₁ ≠ k₂)
    (ha : k₁ ∉ X₀ ∧ k₁ ∉ X₁ ∧ k₁ ∉ X₂ ∧ k₁ ∉ X₃) (hb : k₂ ∉ X₀ ∧ k₂ ∉ X₁ ∧ k₂ ∉ X₂ ∧ k₂ ∉ X₃) (hQ : ruleQ L X₀ X₁ X₂ X₃ k₁ k₂ = 1) :
    ∃ X Y : Finset V, #X = 2 + j ∧ #Y = 2 + j ∧ Disjoint X Y ∧
      ∀ (e₁ : Fin (2 + j) ≃ {v // v ∈ X}) (e₂ : Fin (2 + j) ≃ {v // v ∈ Y}),
        j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
  -- the classes in the right order
  have key : ∀ X₀ X₁ X₂ X₃ : Finset V, FourClasses s X₀ X₁ X₂ X₃ → (k₁ ∉ X₀ ∧ k₁ ∉ X₁ ∧ k₁ ∉ X₂ ∧ k₁ ∉ X₃) →
      (k₂ ∉ X₀ ∧ k₂ ∉ X₁ ∧ k₂ ∉ X₂ ∧ k₂ ∉ X₃) → pairValue L (insert k₁ X₀) (insert k₂ X₁) = 1 →
      pairValue L (insert k₁ X₂) (insert k₂ X₃) = 1 → pairValue L X₀ X₃ = 1 → pairValue L X₂ X₁ = 1 →
      pairValue L (insert k₁ X₀) (insert k₂ X₃) * pairValue L (insert k₁ X₂) (insert k₂ X₁) * pairValue L X₀ X₁ *
        pairValue L X₂ X₃ = 0 → ∃ X Y : Finset V, #X = 2 + j ∧ #Y = 2 + j ∧ Disjoint X Y ∧
          ∀ (e₁ : Fin (2 + j) ≃ {v // v ∈ X}) (e₂ : Fin (2 + j) ≃ {v // v ∈ Y}),
            j * 2 ≤ pairRank (fun p u => L (e₁ p).val (e₂ u).val) 2 j j 2 := by
    intro X₀ X₁ X₂ X₃ hX ha hb p01 p23 q03 q21 h0
    obtain ⟨a0, a1, a2, a3⟩ := ha
    obtain ⟨b0, b1, b2, b3⟩ := hb
    have hX' := hX
    obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := hX'
    refine ⟨insert k₁ (X₀ ∪ X₂), insert k₂ (X₁ ∪ X₃), ?_, ?_, ?_, fun e₁ e₂ =>
      pairRank_of_ruleQ hL hj1 hX hk a0 a1 a2 a3 b0 b1 b2 b3 p01 p23 q03 q21 h0 e₁ e₂⟩
    · rw [card_insert_of_notMem (by rw [mem_union, not_or]; exact ⟨a0, a2⟩), card_union_of_disjoint d02, c0, c2, hj]; ring
    · rw [card_insert_of_notMem (by rw [mem_union, not_or]; exact ⟨b1, b3⟩), card_union_of_disjoint d13, c1, c3, hj]; ring
    · rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or, mem_union, not_or, mem_union, not_or, disjoint_union_left,
        disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hk, a1, a3⟩, ⟨b0, b2⟩, ⟨d01, d03⟩, d12.symm, d23⟩
  have h1 : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
  have h2 : ∀ a b c d : ZMod 2, a * b * c * d = 1 → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by decide
  rcases h1 _ _ hQ with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨p1, p2, p3, p4⟩ := h2 _ _ _ _ h3
    exact key X₀ X₁ X₂ X₃ hX ha hb p1 p2 p3 p4 h4
  · obtain ⟨p1, p2, p3, p4⟩ := h2 _ _ _ _ h4
    obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := hX
    exact key X₀ X₃ X₂ X₁ ⟨c0, c3, c2, c1, d03, d02, d01, d23.symm, d13.symm, d12.symm⟩ ⟨ha.1, ha.2.2.2, ha.2.2.1, ha.2.1⟩
      ⟨hb.1, hb.2.2.2, hb.2.2.1, hb.2.1⟩ p1 p2 p3 p4 h3

end OddCrossing
