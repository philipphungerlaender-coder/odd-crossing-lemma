import OddCrossing.Form.Detectors
import OddCrossing.Transfer.Drawings

/-! Random partitions of the vertices: linear inequalities for bipartite graphs give inequalities for all graphs. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Weights

variable {V : Type} [Fintype V]

/-- The probability of the set `S` if every vertex is chosen independently with probability `α`. -/
def wt (α β : ℝ) (S : Finset V) : ℝ := α ^ #S * β ^ #(Sᶜ)

theorem wt_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (S : Finset V) : 0 ≤ wt α β S := by unfold wt; positivity

/-- The probability that `P` is contained in the set and `Q` is disjoint to it. -/
theorem sum_wt {α β : ℝ} (h : α + β = 1) (P Q : Finset V) (hPQ : Disjoint P Q) :
    ∑ S : Finset V, (if P ⊆ S ∧ Disjoint Q S then wt α β S else 0) = α ^ #P * β ^ #Q := by
  have h1 := prod_add (fun i => if i ∈ Q then 0 else α) (fun i => if i ∈ P then 0 else β) (univ : Finset V)
  have h2 : ∀ i, ((if i ∈ Q then 0 else α) + if i ∈ P then 0 else β) =
      (if i ∈ P then α else 1) * if i ∈ Q then β else 1 := by
    intro i
    by_cases hP : i ∈ P
    · have hQ : i ∉ Q := disjoint_left.mp hPQ hP
      simp [hP, hQ]
    · by_cases hQ : i ∈ Q <;> simp [hP, hQ, h]
  rw [prod_congr rfl fun i _ => h2 i, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const,
    prod_const, powerset_univ] at h1
  rw [h1]
  apply sum_congr rfl; intro S _
  split_ifs with hS
  · have e1 : ∏ i ∈ S, (if i ∈ Q then 0 else α) = α ^ #S := by
      rw [prod_congr rfl fun i hi => ite_eq_right (disjoint_right.mp hS.2 hi), prod_const]
    have e2 : ∏ i ∈ univ \ S, (if i ∈ P then 0 else β) = β ^ #(Sᶜ) := by
      rw [← compl_eq_univ_sdiff, prod_congr rfl fun i hi => ite_eq_right fun h' => mem_compl.mp hi (hS.1 h'), prod_const]
    rw [e1, e2]; rfl
  · symm
    rcases not_and_or.mp hS with h3 | h3
    · obtain ⟨i, hi, hi'⟩ := not_subset.mp h3
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hi'⟩) (ite_eq_left hi)
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h3
      apply mul_eq_zero_of_left
      exact prod_eq_zero hi' (ite_eq_left hi)

theorem sum_wt_one {α β : ℝ} (h : α + β = 1) : ∑ S : Finset V, wt α β S = 1 := by
  simpa using sum_wt h (∅ : Finset V) ∅ (disjoint_empty_left _)

/-- The expected number of vertices. -/
theorem sum_wt_card {α β : ℝ} (h : α + β = 1) : ∑ S : Finset V, wt α β S * #S = α * Fintype.card V := by
  have h1 : ∀ S : Finset V, wt α β S * #S = ∑ v, if ({v} : Finset V) ⊆ S ∧ Disjoint ∅ S then wt α β S else 0 := by
    intro S
    simp only [singleton_subset_iff, disjoint_empty_left, and_true]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, sum_congr rfl fun v _ => sum_wt h {v} ∅ (disjoint_empty_right _)]
  simp [mul_comm]

/-- Exactly one of the vertices `x`, `y` is chosen. -/
def sep (S : Finset V) (x y : V) : Prop := (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)

omit [Fintype V] in
theorem sep_ite (S : Finset V) (x y : V) (r : ℝ) :
    (if sep S x y then r else 0) = (if x ∈ S ∧ y ∉ S then r else 0) + if y ∈ S ∧ x ∉ S then r else 0 := by
  unfold sep
  by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp [h1, h2]

theorem sum_wt_sep {α β : ℝ} (h : α + β = 1) {x y : V} (hxy : x ≠ y) :
    ∑ S : Finset V, (if sep S x y then wt α β S else 0) = 2 * α * β := by
  have key : ∀ x y : V, x ≠ y → ∑ S : Finset V, (if x ∈ S ∧ y ∉ S then wt α β S else 0) = α * β := by
    intro x y hxy
    have := sum_wt h {x} {y} (by simpa using hxy)
    simpa using this
  rw [sum_congr rfl fun S _ => sep_ite S x y _, sum_add_distrib, key x y hxy, key y x hxy.symm]; ring

theorem sum_wt_sep_two {α β : ℝ} (h : α + β = 1) {x y z w : V} (h1 : x ≠ y) (h2 : z ≠ w) (h3 : x ≠ z) (h4 : x ≠ w)
    (h5 : y ≠ z) (h6 : y ≠ w) :
    ∑ S : Finset V, (if sep S x y ∧ sep S z w then wt α β S else 0) = (2 * α * β) ^ 2 := by
  have key : ∀ x y z w : V, x ≠ y → z ≠ w → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      ∑ S : Finset V, (if (x ∈ S ∧ y ∉ S) ∧ (z ∈ S ∧ w ∉ S) then wt α β S else 0) = α ^ 2 * β ^ 2 := by
    intro x y z w h1 h2 h3 h4 h5 h6
    have h7 := sum_wt h {x, z} {y, w} (by
      rw [disjoint_left]; intro a ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hb | hb
      · exact h1 hb
      · exact h4 hb
      · exact h5 hb.symm
      · exact h2 hb)
    rw [card_pair h3, card_pair h6] at h7
    refine Eq.trans ?_ h7
    apply sum_congr rfl; intro S _
    congr 1
    apply propext
    simp only [insert_subset_iff, singleton_subset_iff, disjoint_insert_left, disjoint_singleton_left]
    tauto
  have h7 : ∀ S : Finset V, (if sep S x y ∧ sep S z w then wt α β S else 0) =
      (if (x ∈ S ∧ y ∉ S) ∧ (z ∈ S ∧ w ∉ S) then wt α β S else 0) +
      (if (x ∈ S ∧ y ∉ S) ∧ (w ∈ S ∧ z ∉ S) then wt α β S else 0) +
      (if (y ∈ S ∧ x ∉ S) ∧ (z ∈ S ∧ w ∉ S) then wt α β S else 0) +
      if (y ∈ S ∧ x ∉ S) ∧ (w ∈ S ∧ z ∉ S) then wt α β S else 0 := by
    intro S
    unfold sep
    by_cases e1 : x ∈ S <;> by_cases e2 : y ∈ S <;> by_cases e3 : z ∈ S <;> by_cases e4 : w ∈ S <;> simp [e1, e2, e3, e4]
  rw [sum_congr rfl fun S _ => h7 S, sum_add_distrib, sum_add_distrib, sum_add_distrib, key x y z w h1 h2 h3 h4 h5 h6,
    key x y w z h1 h2.symm h4 h3 h6 h5, key y x z w h1.symm h2 h5 h6 h3 h4, key y x w z h1.symm h2.symm h6 h5 h4 h3]
  ring

end Weights

section Cuts

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The endpoint in `S` of an edge that leaves `S`. -/
def cutA (S : Finset V) (e : {e // sep S (G.src e) (G.dst e)}) : {v // v ∈ S} :=
  if h : G.src e.val ∈ S then ⟨G.src e.val, h⟩ else ⟨G.dst e.val, (e.property.resolve_left fun h' => h h'.1).2⟩

/-- The other endpoint of an edge that leaves `S`. -/
def cutB (S : Finset V) (e : {e // sep S (G.src e) (G.dst e)}) : {v // v ∉ S} :=
  if h : G.src e.val ∈ S then ⟨G.dst e.val, (e.property.resolve_right fun h' => h'.1 h).2⟩ else ⟨G.src e.val, h⟩

omit [Fintype V] [Fintype E] in
theorem cut_ends (S : Finset V) : Ends G Subtype.val Subtype.val Subtype.val (cutA (G := G) S) (cutB (G := G) S) := by
  intro e
  by_cases h : G.src e.val ∈ S
  · left; simp only [cutA, cutB, h, dite_true, and_self]
  · right; simp only [cutA, cutB, h, dite_false, and_self]

omit [Fintype V] [Fintype E] in
theorem cut_injective (S : Finset V) (e f : {e // sep S (G.src e) (G.dst e)}) (h1 : cutA S e = cutA S f)
    (h2 : cutB S e = cutB S f) : e = f := by
  apply Subtype.ext
  apply G.simple
  rcases cut_ends S e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cut_ends S f with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rw [h3, h4, h5, h6, h1, h2] <;> simp

/-- The linear inequality with the parameters `p`, `q` and `Q` for the edges between a set of vertices and its
complement. -/
def CutBound (G : Graph V E) (q Q : ℕ) : Prop :=
  ∀ (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2), (∀ x y, x ≠ y → ε x y + ε y x = 1) → ∀ (S : Finset V) (p : ℕ),
    2 * ((p * q : ℤ) * ((Fintype.card {e // sep S (G.src e) (G.dst e)} : ℤ) - Q * #S - (p + 1) * #(Sᶜ))) ≤
      oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val

theorem card_mem (S : Finset V) : Fintype.card {v // v ∈ S} = #S := Fintype.card_coe S

theorem card_notMem (S : Finset V) : Fintype.card {v // v ∉ S} = #(Sᶜ) := by
  rw [Fintype.card_subtype]; congr 1; ext v; simp

/-- Small sets do not matter. -/
theorem cutBound_of_large {q Q : ℕ} (h : ∀ (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2),
    (∀ x y, x ≠ y → ε x y + ε y x = 1) → ∀ (S : Finset V) (p : ℕ), p < #S ∨ Q ≤ #(Sᶜ) →
    2 * ((p * q : ℤ) * ((Fintype.card {e // sep S (G.src e) (G.dst e)} : ℤ) - Q * #S - (p + 1) * #(Sᶜ))) ≤
      oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val) : CutBound G q Q := by
  intro ρ ε hε S p
  by_cases h' : p < #S ∨ Q ≤ #(Sᶜ)
  · exact h ρ ε hε S p h'
  · push Not at h'
    have hpq : (0 : ℤ) ≤ p * q := by positivity
    have h1 := card_edges_le (cut_injective (G := G) S)
    rw [card_mem, card_notMem] at h1
    have h2 : (Fintype.card {e // sep S (G.src e) (G.dst e)} : ℤ) ≤ #S * #(Sᶜ) := by exact_mod_cast h1
    have h3 : (#(Sᶜ) : ℤ) ≤ Q := by exact_mod_cast h'.2.le
    have h4 : (0 : ℤ) ≤ #S := Int.natCast_nonneg _
    have h6 : (Fintype.card {e // sep S (G.src e) (G.dst e)} : ℤ) - Q * #S - (p + 1) * #(Sᶜ) ≤ 0 := by
      have h7 := mul_le_mul_of_nonneg_left h3 h4
      have h8 : (0 : ℤ) ≤ (p + 1) * #(Sᶜ) := by positivity
      nlinarith
    have h7 := mul_nonpos_of_nonneg_of_nonpos hpq h6
    have h8 : (0 : ℤ) ≤ oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val :=
      Int.natCast_nonneg _
    linarith

theorem cutBound_detector (q : ℕ) (hq : 1 ≤ q) (hD : ∀ d, q + 2 ≤ d → Detector d (q - 1) (d - q - 2)) :
    CutBound G q (q + 1) := by
  apply cutBound_of_large
  intro ρ ε hε S p h
  have h1 := par_bound_detector (J := fun e f : {e // sep S (G.src e) (G.dst e)} => parityForm G ρ ε e.val f.val)
    (cut_injective S) (par_of_ends (cut_ends S) Subtype.val_injective Subtype.val_injective
      (fun i j h' => j.property (h' ▸ i.property)) Subtype.val_injective hε) p q (by rw [card_mem, card_notMem]; exact h)
    fun i hi => radical_of_detector hq hi (hD _ hi)
  rw [card_mem, card_notMem] at h1
  refine le_trans ?_ h1
  have hpq : (0 : ℤ) ≤ p * q := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ hpq
  have : (0 : ℤ) ≤ (p + 1) * (q + 1) := by positivity
  push_cast
  linarith

/-- The expected number of the counted pairs. -/
theorem sum_wt_odd {α β : ℝ} (h : α + β = 1) {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (D : AdmissibleDrawing G)
    (hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) :
    ∑ S : Finset V, wt α β S * (oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val) =
      (2 * α * β) ^ 2 * (2 * independentOddCount D) := by
  have h1 : ∀ S : Finset V, wt α β S * (oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f =>
      parityForm G ρ ε e.val f.val) = ∑ e, ∑ f, if sep S (G.src e) (G.dst e) ∧ sep S (G.src f) (G.dst f) then
        (if Independent G e f ∧ Odd (crossings D e f) then wt α β S else 0) else 0 := by
    intro S
    have h2 : (oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val) =
        #{ef : E × E | (sep S (G.src ef.1) (G.dst ef.1) ∧ sep S (G.src ef.2) (G.dst ef.2)) ∧
          Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} := by
      unfold oddCard
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have h3 : ∀ e f : {e // sep S (G.src e) (G.dst e)}, (cutA S e ≠ cutA S f ∧ cutB S e ≠ cutB S f ∧
          parityForm G ρ ε e.val f.val = 1) ↔ Independent G e.val f.val ∧ Odd (crossings D e.val f.val) := by
        intro e f
        have h4 := (cut_ends S).independent Subtype.val_injective Subtype.val_injective
          (fun i j h' => j.property (h' ▸ i.property)) e f
        rw [← and_assoc, ← h4]
        exact and_congr_right fun h5 => hJ _ _ h5
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨(x.val.1.val, x.val.2.val), ⟨x.val.1.property, x.val.2.property⟩, (h3 _ _).mp x.property⟩
          invFun := fun x => ⟨(⟨x.val.1, x.property.1.1⟩, ⟨x.val.2, x.property.1.2⟩), (h3 _ _).mpr x.property.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
    rw [h2, card_filter, Nat.cast_sum, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl; intro e _; apply sum_congr rfl; intro f _
    simp only [ite_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, sum_congr rfl fun e _ => sum_comm]
  have h5 : ∀ e f, (∑ S : Finset V, if sep S (G.src e) (G.dst e) ∧ sep S (G.src f) (G.dst f) then
      (if Independent G e f ∧ Odd (crossings D e f) then wt α β S else 0) else 0) =
        if Independent G e f ∧ Odd (crossings D e f) then (2 * α * β) ^ 2 else 0 := by
    intro e f
    split_ifs with h6
    · obtain ⟨c1, c2, c3, c4⟩ := h6.1
      exact sum_wt_sep_two h (G.loopless e) (G.loopless f) c1 c2 c3 c4
    · simp
  rw [sum_congr rfl fun e _ => sum_congr rfl fun f _ => h5 e f]
  have h6 := two_mul_independentOddCount D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type] at h6
  have h7 : (2 * independentOddCount D : ℝ) = ∑ e, ∑ f, if Independent G e f ∧ Odd (crossings D e f) then (1 : ℝ) else 0 := by
    exact_mod_cast h6.symm
  rw [h7, mul_sum]
  apply sum_congr rfl; intro e _
  rw [mul_sum]
  apply sum_congr rfl; intro f _
  split_ifs <;> ring

/-- The inequality for a random partition. -/
theorem average_inequality (G : Graph V E) {q Q : ℕ} (hG : CutBound G q Q) (p : ℕ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h : α + β = 1) :
    (p * q : ℝ) * (2 * α * β * Fintype.card E - Q * (α * Fintype.card V) - (p + 1) * (β * Fintype.card V)) ≤
      4 * α ^ 2 * β ^ 2 * independentOddCrossingNumber G := by
  obtain ⟨D, hDn⟩ := exists_independentOddCount G
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  have h1 := sum_wt_odd h (ρ := ρ) (ε := ε) D hJ
  obtain ⟨c, hc⟩ : ∃ c : Finset V → ℝ, ∀ S, c S = ∑ e, if sep S (G.src e) (G.dst e) then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have h2 : ∀ S : Finset V, wt α β S * (2 * ((p * q : ℝ) * (c S - Q * #S - (p + 1) * (Fintype.card V - #S)))) ≤
      wt α β S * (oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val) := by
    intro S
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hα hβ S)
    have h3 := hG ρ ε hε S p
    have h4 : ((Fintype.card {e // sep S (G.src e) (G.dst e)} : ℕ) : ℝ) = c S := by
      rw [Fintype.card_subtype, card_filter, hc]; push_cast; rfl
    have h5 : ((#(Sᶜ) : ℕ) : ℝ) = Fintype.card V - #S := by
      rw [card_compl, Nat.cast_sub (card_le_univ S)]
    rw [← h4, ← h5]
    exact_mod_cast h3
  have h3 := sum_le_sum (s := univ) fun S _ => h2 S
  rw [h1, hDn] at h3
  have h4 : ∑ S : Finset V, wt α β S * c S = 2 * α * β * Fintype.card E := by
    simp only [hc, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm, sum_congr rfl fun e _ => sum_wt_sep h (G.loopless e), sum_const, card_univ, nsmul_eq_mul]; ring
  have h5 : ∑ S : Finset V, wt α β S * (2 * ((p * q : ℝ) * (c S - Q * #S - (p + 1) * (Fintype.card V - #S)))) =
      2 * ((p * q : ℝ) * (2 * α * β * Fintype.card E - Q * (α * Fintype.card V) -
        (p + 1) * (Fintype.card V - α * Fintype.card V))) := by
    have h6 : ∑ S : Finset V, wt α β S * Fintype.card V = Fintype.card V := by
      rw [← sum_mul, sum_wt_one h, one_mul]
    have h7 : ∀ S : Finset V, wt α β S * (2 * ((p * q : ℝ) * (c S - Q * #S - (p + 1) * (Fintype.card V - #S)))) =
        2 * (p * q) * (wt α β S * c S) - 2 * (p * q) * Q * (wt α β S * #S) -
          2 * (p * q) * (p + 1) * (wt α β S * Fintype.card V) + 2 * (p * q) * (p + 1) * (wt α β S * #S) := by
      intro S; ring
    rw [sum_congr rfl fun S _ => h7 S, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum, h4, h6, sum_wt_card h]
    ring
  rw [h5] at h3
  have h6 : (Fintype.card V : ℝ) - α * Fintype.card V = β * Fintype.card V := by
    linear_combination (-(Fintype.card V : ℝ)) * h
  rw [h6] at h3
  linarith

/-- The cubic bound from the linear inequalities with fixed `q` and `Q`. -/
theorem cubic_of_cutBound (G : Graph V E) {q Q : ℕ} (hQ : 1 ≤ Q) (hG : CutBound G q Q) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) (hn0 : 0 < n) (h : 3 * (Q + 1) * n ≤ 2 * e) :
    2 / 27 * (q / Q) * (e ^ 3 / n ^ 2) * (1 - 3 * n / (2 * e - 3 * Q * n)) ≤ independentOddCrossingNumber G := by
  have hQ0 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have he0 : 0 < e := by nlinarith
  -- the parameters
  set c := e / n with hc
  have hec : e = c * n := by rw [hc]; field_simp
  have hc1 : 3 * (Q + 1) ≤ 2 * c := by
    rw [hec] at h
    have : 3 * ((Q : ℝ) + 1) * n ≤ (2 * c) * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  have hc0 : 0 < c := by linarith
  set β := 3 * (Q : ℝ) / (2 * c) with hβ
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by positivity)]; linarith
  have hβc : β * c = 3 * (Q : ℝ) / 2 := by rw [hβ]; field_simp
  set z := (2 * c - 3 * (Q : ℝ)) / 3 with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ (by norm_num)]; linarith
  have hzα : z = 2 * c * (1 - β) / 3 := by rw [hz]; linear_combination (2 / 3) * hβc
  set p : ℕ := ⌊z⌋₊ with hp
  have hp1 : (p : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hp2 : z < p + 1 := Nat.lt_floor_add_one _
  have h1 := average_inequality G hG p (α := 1 - β) (β := β) (by linarith) hβ0.le (by ring)
  rw [← hn, ← he] at h1
  clear_value p
  have h2 : (p * q : ℝ) * (2 * (1 - β) * β * e - Q * ((1 - β) * n) - (p + 1) * (β * n)) =
      q * n * β * (p * (2 * z - p - 1)) := by
    rw [hzα]
    clear_value z β c
    rw [hec]
    linear_combination (2 / 3 * p * q * n * (1 - β)) * hβc
  have h3 : z * (z - 1) ≤ p * (2 * z - p - 1) := by nlinarith
  have h4 : β * (q * n * (z * (z - 1))) ≤ β * (4 * (1 - β) ^ 2 * β * independentOddCrossingNumber G) := by
    have h5 : q * n * β * (z * (z - 1)) ≤ 4 * (1 - β) ^ 2 * β ^ 2 * independentOddCrossingNumber G := by
      refine le_trans ?_ h1
      rw [h2]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h5 := le_of_mul_le_mul_left h4 hβ0
  have h6 : 0 < 4 * (1 - β) ^ 2 * β := by have : 0 < 1 - β := by linarith
                                          positivity
  apply le_of_mul_le_mul_left _ h6
  refine le_trans (le_of_eq ?_) h5
  have hz0 : 0 < z := by linarith
  have h7 : 2 * e - 3 * Q * n = 3 * n * z := by rw [hz]; clear_value z β c; rw [hec]; ring
  have h8 : 1 - β = 3 * z / (2 * c) := by rw [hzα]; field_simp
  rw [h7, h8]
  clear_value z β c
  rw [hβ, hec]
  field_simp
  ring

/-- The crossing lemma for all graphs from the local form with a fixed parameter `q`. -/
theorem cubic_bound (G : Graph V E) (q : ℕ) (hq : 1 ≤ q) (hD : ∀ d, q + 2 ≤ d → Detector d (q - 1) (d - q - 2))
    {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hn0 : 0 < n) (h : 3 * (q + 2) * n ≤ 2 * e) :
    2 / 27 * (q / (q + 1)) * (e ^ 3 / n ^ 2) * (1 - 3 * n / (2 * e - 3 * (q + 1) * n)) ≤
      independentOddCrossingNumber G := by
  have h1 := cubic_of_cutBound G (by omega) (cutBound_detector (G := G) q hq hD) hn he hn0 (by push_cast; linarith)
  push_cast at h1
  exact h1

end Cuts

end OddCrossing
