import OddCrossing.Partition.Average
import OddCrossing.MinDegree.Doubling
import Mathlib.Tactic.LinearCombination

/-! The transfer theorem for pieces of vertices. A piece of a vertex `u` has `s` arms along different edges at `u`. The pieces
of the vertices in a set `S` and the vertices in a set `T` form a bipartite graph in which all vertices of the first class
have the same degree `s`, so the local form is only needed for tournaments with `s` vertices. For `s = 2 * q + 1` this is the
balanced case. The drawing of the graph gives a matrix for the arms. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {V E P : Type} [Fintype V] [Fintype E] [Fintype P] {G : Graph V E}

/-- The matrix for the arms: the matrix of the double graph, and an order of the pieces of the same vertex. -/
def armJ (G : Graph V E) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2) {s : ℕ} (v : P → V)
    (h : P × Fin s → E × Bool) (f g : P × Fin s) : ZMod 2 :=
  dJ G ρ ε (h f) (h g) + if v f.1 = v g.1 ∧ Fintype.equivFin P f.1 < Fintype.equivFin P g.1 then 1 else 0

variable {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} {s q : ℕ} {v : P → V} {h : P × Fin s → E × Bool}

theorem arm_injective (hv : ∀ x, dA G (h x) = v x.1) (hh : ∀ i, Function.Injective fun k => h (i, k))
    (f g : P × Fin s) (h1 : f.1 = g.1) (h2 : dB G (h f) = dB G (h g)) : f = g := by
  obtain ⟨i, k⟩ := f
  obtain ⟨j, l⟩ := g
  simp only at h1
  subst h1
  have h3 : h (i, k) = h (i, l) := double_injective _ _ (by rw [hv, hv]) h2
  rw [hh i h3]

theorem armJ_add (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) (hv : ∀ x, dA G (h x) = v x.1) (f g : P × Fin s) :
    armJ G ρ ε v h f g + armJ G ρ ε v h g f =
      (if v f.1 = v g.1 ∧ f.1 = g.1 then 1 else 0) + if dB G (h f) = dB G (h g) then 1 else 0 := by
  have h1 := dJ_add (G := G) (ρ := ρ) hε (h f) (h g)
  rw [hv, hv] at h1
  unfold armJ
  by_cases h2 : v f.1 = v g.1
  · rcases lt_trichotomy (Fintype.equivFin P f.1) (Fintype.equivFin P g.1) with h3 | h3 | h3
    · have h4 : f.1 ≠ g.1 := fun h' => by rw [h'] at h3; exact lt_irrefl _ h3
      simp only [h2, h3, h4, not_lt.mpr h3.le, and_true, and_false, ↓reduceIte] at h1 ⊢
      linear_combination h1 + zmod2_add_self (1 : ZMod 2)
    · have h4 : f.1 = g.1 := (Fintype.equivFin P).injective h3
      simp only [h4, lt_irrefl, and_true, and_false, ↓reduceIte] at h1 ⊢
      linear_combination h1
    · have h4 : f.1 ≠ g.1 := fun h' => by rw [h'] at h3; exact lt_irrefl _ h3
      simp only [h2, h3, h4, not_lt.mpr h3.le, and_true, and_false, ↓reduceIte] at h1 ⊢
      linear_combination h1 + zmod2_add_self (1 : ZMod 2)
  · have h3 : ¬v g.1 = v f.1 := fun h' => h2 h'.symm
    simp only [h2, h3, false_and, ↓reduceIte] at h1 ⊢
    linear_combination h1

/-- The conditions of the transfer theorem hold for the arms. -/
theorem par_arm (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) (hv : ∀ x, dA G (h x) = v x.1)
    (hh : ∀ i, Function.Injective fun k => h (i, k)) :
    Par (fun f : P × Fin s => f.1) (fun f => dB G (h f)) (armJ G ρ ε v h) := by
  obtain ⟨wA, wB, eA, eB, h1⟩ := (par_double (G := G) (ρ := ρ) hε).form
  refine ⟨⟨fun i g => wA (v i) (h g) + if v i = v g.1 ∧ Fintype.equivFin P i < Fintype.equivFin P g.1 then 1 else 0,
    fun j g => wB j (h g), fun f i => eA (h f) (v i), fun f j => eB (h f) j, fun f g => ?_⟩, fun f g h2 h3 => ?_,
    fun f g h2 h3 => ?_⟩
  · unfold armJ
    rw [h1, hv, hv]; ring
  · have h4 := armJ_add (ρ := ρ) (h := h) hε hv f g
    rw [ite_eq_right fun h' => h2 h'.2, ite_eq_right h3, add_zero] at h4
    linear_combination h4 - zmod2_add_self (armJ G ρ ε v h g f)
  · rw [armJ_add hε hv, ite_eq_left ⟨congrArg v h3, h3⟩, ite_eq_right fun h4 => h2 (arm_injective hv hh f g h3 h4), add_zero]

/-! ### Counting -/

/-- The ordered pairs of different edges of the double graph with the same first endpoint in `S`. -/
theorem card_adjacent (G : Graph V E) (S : Finset V) :
    #{x : (E × Bool) × (E × Bool) | dA G x.1 ∈ S ∧ dA G x.1 = dA G x.2 ∧ x.1 ≠ x.2} =
      ∑ v ∈ S, degree G v * (degree G v - 1) := by
  have h1 : ({x : (E × Bool) × (E × Bool) | dA G x.1 ∈ S ∧ dA G x.1 = dA G x.2 ∧ x.1 ≠ x.2} : Finset _) =
      S.biUnion fun v => ({f : E × Bool | dA G f = v} : Finset _).offDiag := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨dA G x.1, h1, rfl, h2.symm, h3⟩
    · rintro ⟨v, hv, h2, h3, h4⟩; exact ⟨h2.symm ▸ hv, h2.trans h3.symm, h4⟩
  rw [h1, card_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    have h2 : #{f : E × Bool | dA G f = v} = degree G v := by
      rw [← card_fiber (G := G) v, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [offDiag_card, h2, Nat.mul_sub, mul_one]
  · intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hx hx'
    exact hvw (hx.1.symm.trans hx'.1)

omit [Fintype V] [Fintype E] in
theorem independent_of_ends {f g : E × Bool} (h1 : dA G f ≠ dA G g) (h2 : dB G f ≠ dB G g) (h3 : dA G f ≠ dB G g)
    (h4 : dB G f ≠ dA G g) : Independent G f.1 g.1 := by
  obtain ⟨e, s⟩ := f
  obtain ⟨e', s'⟩ := g
  unfold Independent
  cases s <;> cases s' <;> simp only [dA, dB, ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4 ⊢
  · exact ⟨h2, h4, h3, h1⟩
  · exact ⟨h4, h2, h1, h3⟩
  · exact ⟨h3, h1, h2, h4⟩
  · exact ⟨h1, h3, h4, h2⟩

omit [Fintype V] [Fintype E] in
theorem dA_or (e : E) (s : Bool) : G.src e = dA G (e, s) ∨ G.dst e = dA G (e, s) := by
  unfold dA; cases s <;> simp

omit [Fintype V] [Fintype E] in
theorem dB_or (e : E) (s : Bool) : G.src e = dB G (e, s) ∨ G.dst e = dB G (e, s) := by
  unfold dB; cases s <;> simp

/-- The pairs of edges of the double graph with first endpoints in `S` that belong to a pair of edges. -/
theorem pair_count_tails (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) (hε0 : ∀ x, ε x x = 0) (S : Finset V) (e e' : E) :
    (∑ s : Bool, ∑ s' : Bool, if dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧
      dB G (e, s) ≠ dB G (e', s') ∧ dJ G ρ ε (e, s) (e', s') = 1 then 1 else 0) ≤
      (if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then 4 else 0) +
        ∑ v ∈ S, if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e' then 1 else 0 := by
  have h1 : (∑ s : Bool, ∑ s' : Bool, if dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧
      dB G (e, s) ≠ dB G (e', s') ∧ dJ G ρ ε (e, s) (e', s') = 1 then 1 else 0) ≤
      (if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then 4 else 0) +
        if e ≠ e' ∧ ¬Independent G e e' then 1 else 0 := by
    refine le_trans (sum_le_sum fun s _ => sum_le_sum fun s' _ => ?_) (pair_count hε hε0 e e')
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd h2.2.2 h3
    · exact Nat.zero_le _
    · exact le_rfl
  by_cases h2 : e ≠ e' ∧ ¬Independent G e e'
  swap
  · rw [ite_eq_right h2, add_zero] at h1; exact h1.trans (Nat.le_add_right _ _)
  rw [ite_eq_left h2, ite_eq_right fun h3 => h2.2 h3.1, zero_add] at h1
  rw [ite_eq_right fun h3 => h2.2 h3.1, zero_add]
  by_cases h3 : ∃ s s', dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧ dB G (e, s) ≠ dB G (e', s')
  swap
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    exact sum_eq_zero fun s _ => sum_eq_zero fun s' _ => ite_eq_right fun h4 =>
      h3 ⟨s, s', h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1⟩
  obtain ⟨s, s', h4, h5, h6, h7⟩ := h3
  have h8 : ∃ v ∈ S, (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) := by
    have h9 : dA G (e, s) = dB G (e', s') ∨ dB G (e, s) = dA G (e', s') := by
      by_contra h9
      push Not at h9
      exact h2.2 (independent_of_ends h6 h7 h9.1 h9.2)
    rcases h9 with h9 | h9
    · exact ⟨_, h4, dA_or e s, by rw [h9]; exact dB_or e' s'⟩
    · exact ⟨_, h5, by rw [← h9]; exact dB_or e s, dA_or e' s'⟩
  obtain ⟨v, hv, h9, h10⟩ := h8
  refine h1.trans (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) hv))
  rw [ite_eq_left ⟨h9, h10, h2.1⟩]

omit [Fintype V] [Fintype E] in
/-- The same if no edge has both endpoints in `S`. -/
theorem pair_count_one {S : Finset V} (hS : ∀ f, dA G f ∈ S → dB G f ∉ S) (e e' : E) :
    (∑ s : Bool, ∑ s' : Bool, if dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧
      dB G (e, s) ≠ dB G (e', s') ∧ dJ G ρ ε (e, s) (e', s') = 1 then 1 else 0) ≤
      if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then 1 else 0 := by
  by_cases h3 : ∃ s s', dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧
      dB G (e, s) ≠ dB G (e', s') ∧ dJ G ρ ε (e, s) (e', s') = 1
  swap
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    exact sum_eq_zero fun s _ => sum_eq_zero fun s' _ => ite_eq_right fun h4 => h3 ⟨s, s', h4⟩
  obtain ⟨s, s', h4, h5, h6, h7, h8⟩ := h3
  have h9 : dA G (e, s) ≠ dB G (e', s') := fun h => hS _ h5 (h ▸ h4)
  have h10 : dB G (e, s) ≠ dA G (e', s') := fun h => hS _ h4 (h ▸ h5)
  have h12 : parityForm G ρ ε e e' = 1 := by
    unfold dJ at h8; rwa [ite_eq_right h9, add_zero] at h8
  rw [ite_eq_left ⟨independent_of_ends h6 h7 h9 h10, h12⟩]
  have key : ∀ (f : E) (r t : Bool), dA G (f, r) ∈ S → dA G (f, t) ∈ S → t = r := by
    intro f r t h13 h14
    by_contra h
    have h15 : dA G (f, t) = dB G (f, r) := by unfold dA dB; cases r <;> cases t <;> simp at h ⊢
    exact hS _ h13 (h15 ▸ h14)
  calc _ ≤ ∑ t : Bool, ∑ t' : Bool, if t = s ∧ t' = s' then 1 else 0 := by
        refine sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
        by_cases h13 : dA G (e, t) ∈ S ∧ dA G (e', t') ∈ S ∧ dA G (e, t) ≠ dA G (e', t') ∧
            dB G (e, t) ≠ dB G (e', t') ∧ dJ G ρ ε (e, t) (e', t') = 1
        · rw [ite_eq_left h13, ite_eq_left ⟨key e s t h4 h13.1, key e' s' t' h5 h13.2.1⟩]
        · rw [ite_eq_right h13]; exact Nat.zero_le _
    _ = 1 := by simp only [Fintype.sum_bool]; cases s <;> cases s' <;> simp

/-- The ordered pairs of edges of the double graph with first endpoints in `S`, without a common endpoint and with entry
one. -/
def tailPairs (G : Graph V E) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2) (S : Finset V) :
    Finset ((E × Bool) × (E × Bool)) :=
  {x | dA G x.1 ∈ S ∧ dA G x.2 ∈ S ∧ dA G x.1 ≠ dA G x.2 ∧ dB G x.1 ≠ dB G x.2 ∧ dJ G ρ ε x.1 x.2 = 1}

theorem card_tailPairs (S : Finset V) : #(tailPairs G ρ ε S) = ∑ e, ∑ e', ∑ s : Bool, ∑ s' : Bool,
    if dA G (e, s) ∈ S ∧ dA G (e', s') ∈ S ∧ dA G (e, s) ≠ dA G (e', s') ∧ dB G (e, s) ≠ dB G (e', s') ∧
      dJ G ρ ε (e, s) (e', s') = 1 then 1 else 0 := by
  unfold tailPairs
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl; intro e _
  rw [sum_congr rfl fun s _ => Fintype.sum_prod_type _, sum_comm]

theorem sum_independent (D : AdmissibleDrawing G)
    (hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) (k : ℕ) :
    (∑ e, ∑ e', if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then k else 0) = k * (2 * independentOddCount D) := by
  have h3 := two_mul_independentOddCount D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type] at h3
  rw [← h3, mul_sum]
  apply sum_congr rfl; intro e _
  rw [mul_sum]
  apply sum_congr rfl; intro e' _
  by_cases hi : Independent G e e'
  · simp only [hi, true_and, hJ e e' hi]; split_ifs <;> simp
  · simp [hi]

theorem card_tailPairs_le (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) (hε0 : ∀ x, ε x x = 0) (D : AdmissibleDrawing G)
    (hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) (S : Finset V) :
    #(tailPairs G ρ ε S) ≤ 8 * independentOddCount D + ∑ v ∈ S, degree G v * (degree G v - 1) := by
  rw [card_tailPairs]
  refine (sum_le_sum fun e _ => sum_le_sum fun e' _ => pair_count_tails hε hε0 S e e').trans ?_
  simp only [sum_add_distrib]
  rw [sum_independent D hJ]
  have h1 : (∑ e, ∑ e', ∑ v ∈ S, if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e' then 1 else 0) =
      ∑ v ∈ S, degree G v * (degree G v - 1) := by
    calc _ = ∑ e, ∑ v ∈ S, ∑ e', (if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e' then 1 else 0) :=
          sum_congr rfl fun e _ => sum_comm
      _ = ∑ v ∈ S, ∑ e, ∑ e', (if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e' then 1 else 0) :=
          sum_comm
      _ = _ := sum_congr rfl fun v _ => sum_adjacent v
  rw [h1]; omega

theorem card_tailPairs_one (D : AdmissibleDrawing G)
    (hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) {S : Finset V}
    (hS : ∀ f, dA G f ∈ S → dB G f ∉ S) : #(tailPairs G ρ ε S) ≤ 2 * independentOddCount D := by
  rw [card_tailPairs]
  refine (sum_le_sum fun e _ => sum_le_sum fun e' _ => pair_count_one hS e e').trans ?_
  rw [sum_independent D hJ, one_mul]

/-- The number of odd pairs of arms if every edge of the double graph carries at most `m` arms. -/
theorem oddCard_arm_le {S : Finset V} (hvS : ∀ i, v i ∈ S) (hv : ∀ x, dA G (h x) = v x.1) {m : ℕ}
    (hm : ∀ f, #{x | h x = f} ≤ m) :
    oddCard (fun f : P × Fin s => f.1) (fun f => dB G (h f)) (armJ G ρ ε v h) ≤
      m ^ 2 * (#(tailPairs G ρ ε S) + ∑ v ∈ S, degree G v * (degree G v - 1)) := by
  let S' : Finset ((E × Bool) × (E × Bool)) := {x | dA G x.1 ∈ S ∧ dA G x.1 = dA G x.2 ∧ x.1 ≠ x.2}
  have h2 : #S' = ∑ v ∈ S, degree G v * (degree G v - 1) := card_adjacent G S
  have h3 : #(tailPairs G ρ ε S ∪ S') ≤ #(tailPairs G ρ ε S) + ∑ v ∈ S, degree G v * (degree G v - 1) := by
    rw [← h2]; exact card_union_le _ _
  unfold oddCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (card_le_mul_card_image_of_maps_to (t := tailPairs G ρ ε S ∪ S')
    (f := fun x : (P × Fin s) × (P × Fin s) => (h x.1, h x.2)) ?_ (m ^ 2) ?_).trans
    (Nat.mul_le_mul_left _ h3)
  · rintro ⟨x, y⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨h4, h5, h6⟩ := hx
    have hx' : dA G (h x) ∈ S := by rw [hv]; exact hvS _
    have hy' : dA G (h y) ∈ S := by rw [hv]; exact hvS _
    unfold tailPairs
    rw [mem_union, mem_filter, mem_filter]
    by_cases h7 : dA G (h x) = dA G (h y)
    · right; exact ⟨mem_univ _, hx', h7, fun h8 => h5 (congrArg (dB G) h8)⟩
    · left
      refine ⟨mem_univ _, hx', hy', h7, h5, ?_⟩
      rw [hv, hv] at h7
      unfold armJ at h6
      rwa [ite_eq_right fun h8 => h7 h8.1, add_zero] at h6
  · rintro ⟨f, g⟩ -
    have h4 : ({x : (P × Fin s) × (P × Fin s) | (h x.1, h x.2) = (f, g)} : Finset _) ⊆
        ({x | h x = f} : Finset _) ×ˢ ({x | h x = g} : Finset _) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
      simp only [mem_product, mem_filter, mem_univ, true_and]; exact hx
    refine (card_le_card ((filter_subset_filter _ (subset_univ _)).trans h4)).trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul (hm f) (hm g)

/-- **The inequality for pieces of the vertices in `S`.** Every piece has `s` arms, and `δ` is a bound for the radical of the
local form for all tournaments with `s` vertices. All neighbours of the vertices in `S` are in `T`, and `X` is a bound for the
number of pairs of edges of the double graph with first endpoints in `S`. -/
theorem arm_bound (G : Graph V E) {S T : Finset V} (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) (hq' : q < #T)
    (v : P → V) (hvS : ∀ i, v i ∈ S) (h : P × Fin s → E × Bool) (hv : ∀ x, dA G (h x) = v x.1)
    (hh : ∀ i, Function.Injective fun k => h (i, k)) {m : ℕ} (hm : ∀ f, #{x | h x = f} ≤ m) (p : ℕ) {X δ : ℕ}
    (hD : ∀ L : Fin s → Fin s → Prop, IsTournament L →
      finrank (RatFun (Fin s)) (radical (var : Fin s → RatFun (Fin s)) L q (s - q - 1)) ≤ δ)
    (hX : ∀ (D : AdmissibleDrawing G) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2), (∀ x y, x ≠ y → ε x y + ε y x = 1) →
      (∀ x, ε x x = 0) → (∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) →
        independentOddCount D = independentOddCrossingNumber G → #(tailPairs G ρ ε S) ≤ X) :
    2 * ((p * q : ℤ) * (((s : ℤ) - (q + 1)) * Fintype.card P - (p + 1) * #T) - p * (Fintype.card P * δ)) ≤
      m ^ 2 * (X + ∑ v ∈ S, (degree G v : ℤ) * (degree G v - 1)) := by
  obtain ⟨D, hDn⟩ := exists_independentOddCount G
  obtain ⟨ρ, ε', hε', hJ'⟩ := exists_parityForm D
  let ε : V → V → ZMod 2 := fun x y => if x = y then 0 else ε' x y
  have hε : ∀ x y, x ≠ y → ε x y + ε y x = 1 := by
    intro x y hxy
    simp only [ε, ite_eq_right hxy, ite_eq_right hxy.symm]; exact hε' x y hxy
  have hε0 : ∀ x, ε x x = 0 := fun x => ite_eq_left rfl
  have hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f)) := by
    intro e f hi
    rw [← hJ' e f hi]
    obtain ⟨c1, c2, c3, c4⟩ := hi
    unfold parityForm
    simp only [ε, ite_eq_right c1.symm, ite_eq_right c2.symm, ite_eq_right c3.symm, ite_eq_right c4.symm]
  have hc : ∀ i : P, Nat.card {g : P × Fin s // g.1 = i} = s := by
    intro i
    let e : {g : P × Fin s // g.1 = i} ≃ Fin s :=
      { toFun := fun g => g.val.2
        invFun := fun k => ⟨(i, k), rfl⟩
        left_inv := fun g => Subtype.ext (Prod.ext g.property.symm rfl)
        right_inv := fun k => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- the second endpoints are in `T`
  let b : P × Fin s → {w // w ∈ T} := fun f => ⟨dB G (h f), hT _ (by rw [hv]; exact hvS _)⟩
  have hpar : Par (fun f : P × Fin s => f.1) b (armJ G ρ ε v h) :=
    (par_arm (ρ := ρ) hε hv hh).comap id Subtype.val id Function.injective_id Subtype.val_injective Function.injective_id
      (fun _ => rfl) fun _ => rfl
  have hinj : ∀ f g : P × Fin s, f.1 = g.1 → b f = b g → f = g := fun f g h1 h2 =>
    arm_injective hv hh f g h1 (congrArg Subtype.val h2)
  have h1 := par_bound_defects hinj hpar p q (Or.inr (by rw [Fintype.card_coe]; exact hq')) (fun _ => δ) (by
    intro i
    rw [hc i]
    intro _
    exact hD)
  have h2 := (oddCard_arm_le (ρ := ρ) (ε := ε) hvS hv hm).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hX D ρ ε hε hε0 hJ hDn) _))
  have h2' : oddCard (fun f : P × Fin s => f.1) b (armJ G ρ ε v h) ≤
      oddCard (fun f : P × Fin s => f.1) (fun f => dB G (h f)) (armJ G ρ ε v h) := by
    unfold oddCard
    refine Nat.card_le_card_of_injective (fun fg => ⟨fg.val, fg.property.1, fun h' => fg.property.2.1 (Subtype.ext h'),
      fg.property.2.2⟩) fun fg fg' h' => Subtype.ext (Subtype.mk.inj h')
  have h3 : ((∑ v ∈ S, degree G v * (degree G v - 1) : ℕ) : ℤ) = ∑ v ∈ S, (degree G v : ℤ) * (degree G v - 1) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl; intro v _
    rcases Nat.eq_zero_or_pos (degree G v) with h4 | h4
    · rw [h4]; simp
    · rw [Nat.cast_mul, Nat.cast_sub h4]; rfl
  have h4 : (oddCard (fun f : P × Fin s => f.1) b (armJ G ρ ε v h) : ℤ) ≤
      m ^ 2 * (X + ∑ v ∈ S, (degree G v : ℤ) * (degree G v - 1)) := by
    rw [← h3]; exact_mod_cast h2'.trans h2
  refine le_trans ?_ (h1.trans h4)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  have h5 : (0 : ℤ) ≤ (p * q) * ((p + 1) * (q + 1)) := by positivity
  linarith [h5]

end OddCrossing
