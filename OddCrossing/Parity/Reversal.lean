import OddCrossing.Parity.GeneralBlocks
import OddCrossing.Parity.RuleQ

/-! **Reversing one arc.** One vertex `z` is a sink and belongs to the class `0`. The number of the divisions into four classes for which the four
values in the cycle are one does not change modulo four if the arc between two other vertices is reversed. So a second vertex can be a sink of all
other vertices. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Cycle

variable {V : Type*} [DecidableEq V]

/-- The matrix of a tournament in which `z` is a sink. -/
structure Val (M : V → V → ZMod 2) (z : V) : Prop where
  sink : ∀ x, x ≠ z → M x z = 1
  tour : ∀ x y, x ≠ y → M x y + M y x = 1

omit [DecidableEq V] in
lemma Val.row {M : V → V → ZMod 2} {z : V} (h : Val M z) {y : V} (hy : y ≠ z) : M z y = 0 := by
  have h1 := h.tour z y hy.symm
  rw [h.sink y hy] at h1
  linear_combination h1

/-- The product of the four values of a cycle of four classes, with `z` in the class `0`. -/
noncomputable def gk (M : V → V → ZMod 2) (z : V) (C₀ C₁ C₂ C₃ : Finset V) : ZMod 2 :=
  bv M (insert z C₀) C₁ * bv M C₁ C₂ * bv M C₂ C₃ * bv M C₃ (insert z C₀)

noncomputable def tc (M : V → V → ZMod 2) (z : V) (W : Finset V) (c : V → ZMod 4) : ZMod 2 :=
  gk M z (cls W c 0) (cls W c 1) (cls W c 2) (cls W c 3)

omit [DecidableEq V] in
lemma cls_neg (W : Finset V) (c : V → ZMod 4) (i : ZMod 4) :
    cls W (fun v => -c v) i = cls W c (-i) := by
  ext v
  rw [mem_cls, mem_cls, neg_eq_iff_eq_neg]

lemma cls_shift (W : Finset V) (c : V → ZMod 4) (i : ZMod 4) :
    cls W (fun v => if v ∈ W then c v + 2 else 0) i = cls W c (i + 2) := by
  ext v
  rw [mem_cls, mem_cls]
  have h4 : (4 : ZMod 4) = 0 := by decide
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1] at h2
    exact ⟨h1, by rw [← h2]; linear_combination (-1 : ZMod 4) * h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [ite_eq_left h1, h2]; linear_combination h4⟩

lemma cls_refl (W : Finset V) (c : V → ZMod 4) (i : ZMod 4) :
    cls W (fun v => if v ∈ W then 2 - c v else 0) i = cls W c (2 - i) := by
  ext v
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1] at h2
    exact ⟨h1, by rw [← h2]; ring⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [ite_eq_left h1, h2]; ring⟩

omit [DecidableEq V] in
lemma cls_ne {W : Finset V} {c : V → ZMod 4} {i j : ZMod 4} (hij : i ≠ j) {x y : V}
    (hx : x ∈ cls W c i) (hy : y ∈ cls W c j) : x ≠ y := by
  rintro rfl
  rw [mem_cls] at hx hy
  exact hij (hx.2.symm.trans hy.2)

/-- The products as permanents with three beginnings. -/
lemma tc_eq {M : V → V → ZMod 2} {z : V} (hM : Val M z) {W : Finset V} (hz : z ∉ W)
    (c : V → ZMod 4) :
    tc M z W c = per (([(0, fun _ => 1, 0), (1, fun _ => 1, 0), (2, fun _ => 1, 0)] ++
      pts M W c).map (rowOf c)) (W.disjSum {1, 2, 3}) := by
  have h := summand_gen M W c {1, 2, 3} [(fun _ => 1, 0)] [(fun _ => 1, 0)] [(fun _ => 1, 0)] []
  simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil] at h ⊢
  rw [h, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
  have hzc : ∀ i, z ∉ cls W c i := fun i h' => hz (Finset.filter_subset _ _ h')
  rw [blk_row_sink M (hzc 0) (fun y hy => hM.row fun h' => hzc 1 (h' ▸ hy)), blk_border, blk_border,
    blk_col_sink M (hzc 0) (fun x hx => hM.sink x fun h' => hzc 3 (h' ▸ hx))]
  rfl

/-- The arc between `p` and `q` is reversed. -/
def fl (M : V → V → ZMod 2) (p q x y : V) : ZMod 2 :=
  if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then M x y + 1 else M x y

lemma Val.flip {M : V → V → ZMod 2} {z p q : V} (h : Val M z) (hp : p ≠ z) (hq : q ≠ z)
    (_hpq : p ≠ q) : Val (fl M p q) z := by
  constructor
  · intro x hx
    unfold fl
    rw [ite_eq_right, h.sink x hx]
    rintro (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact hq h2.symm
    · exact hp h2.symm
  · intro x y hxy
    unfold fl
    have h1 := h.tour x y hxy
    by_cases h2 : (x = p ∧ y = q) ∨ (x = q ∧ y = p)
    · have h3 : (y = p ∧ x = q) ∨ (y = q ∧ x = p) := by tauto
      rw [ite_eq_left h2, ite_eq_left h3]
      linear_combination h1 + two_eq_zero'
    · have h3 : ¬((y = p ∧ x = q) ∨ (y = q ∧ x = p)) := by tauto
      rw [ite_eq_right h2, ite_eq_right h3, h1]

/-- The rows, with the names of the beginnings and of the vertices. -/
def rowfun (M : V → V → ZMod 2) (ρ : V → ZMod 2) (c : V → ZMod 4) :
    ZMod 4 ⊕ V → V ⊕ ZMod 4 → ZMod 2 :=
  Sum.elim (fun a => rowOf c (a, ρ, 0)) (fun x => rowOf c (c x, M x, 1))

lemma rows_eq (M : V → V → ZMod 2) (ρ : V → ZMod 2) (c : V → ZMod 4) (W : Finset V) :
    (([(0, ρ, 0), (1, ρ, 0), (2, ρ, 0)] ++ pts M W c).map (rowOf c)) =
      (([Sum.inl 0, Sum.inl 1, Sum.inl 2] : List (ZMod 4 ⊕ V)) ++ W.toList.map Sum.inr).map
        (rowfun M ρ c) := by
  simp [pts, rowfun, List.map_map, Function.comp_def]

/-- The change under the reversal is a permanent with another column `q`. -/
lemma tc_flip {M : V → V → ZMod 2} {z p q : V} (hM : Val M z) (hp : p ≠ z) (hq : q ≠ z)
    (hpq : p ≠ q) {W : Finset V} (hz : z ∉ W) (hqW : q ∈ W) (c : V → ZMod 4)
    (hc : c q = c p + 1) :
    tc M z W c + tc (fl M p q) z W c =
      per (([(0, fun y => if y = q then 0 else 1, 0), (1, fun y => if y = q then 0 else 1, 0),
        (2, fun y => if y = q then 0 else 1, 0)] ++
          pts (fun x y => if y = q then (if x = p then 1 else 0) else M x y) W c).map (rowOf c))
            (W.disjSum {1, 2, 3}) := by
  rw [tc_eq hM hz, tc_eq (hM.flip hp hq hpq) hz, rows_eq, rows_eq, rows_eq]
  symm
  refine per_col_add _ _ _ _ (q := Sum.inl q) (Finset.inl_mem_disjSum.2 hqW) ?_ ?_ ?_
  · rintro (a | x) _ (y | y) _ hy
    · have h1 : y ≠ q := fun h => hy (h ▸ rfl)
      simp [rowfun, rowOf, h1]
    · simp [rowfun, rowOf]
    · have h1 : y ≠ q := fun h => hy (h ▸ rfl)
      simp [rowfun, rowOf, h1]
    · simp [rowfun, rowOf]
  · rintro (a | x) _ (y | y) _ hy
    · have h1 : y ≠ q := fun h => hy (h ▸ rfl)
      simp [rowfun, rowOf, h1]
    · simp [rowfun, rowOf]
    · have h1 : y ≠ q := fun h => hy (h ▸ rfl)
      simp only [rowfun, Sum.elim_inr, rowOf, Sum.elim_inl, ite_eq_right h1]
      by_cases h2 : x = q ∧ y = p
      · obtain ⟨rfl, rfl⟩ := h2
        have h3 : ¬(c y = c x + 1) := by
          rw [hc]
          intro h4
          have h5 : (2 : ZMod 4) = 0 := by linear_combination -h4
          exact absurd h5 (by decide)
        rw [ite_eq_right h3, ite_eq_right h3]
      · have h5 : fl M p q x y = M x y := by
          unfold fl
          rw [ite_eq_right]
          tauto
        rw [h5]
    · simp [rowfun, rowOf]
  · rintro (a | x) _
    · simp only [rowfun, Sum.elim_inl, rowOf, ite_true]
      split_ifs
      · decide
      · decide
    · simp only [rowfun, Sum.elim_inr, rowOf, Sum.elim_inl, ite_true]
      by_cases h1 : c q = c x + 1
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
        have h3 := CharTwo.add_self_eq_zero (M x q)
        by_cases h2 : x = p
        · have h5 : fl M p q x q = M x q + 1 := by
            unfold fl
            rw [ite_eq_left (Or.inl ⟨h2, rfl⟩)]
          rw [ite_eq_left h2, h5]
          linear_combination -h3
        · have h5 : fl M p q x q = M x q := by
            unfold fl
            rw [ite_eq_right]
            rintro (⟨h4, _⟩ | ⟨_, h4⟩)
            · exact h2 h4
            · exact hpq h4.symm
          rw [ite_eq_right h2, h5]
          exact h3.symm
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, add_zero]

lemma tc_congr {M M' : V → V → ZMod 2} {z : V} {W : Finset V} {c : V → ZMod 4} (hz : z ∉ W)
    (h : ∀ x ∈ W, ∀ y ∈ W, c y = c x + 1 → M x y = M' x y)
    (h1 : ∀ y ∈ W, M z y = M' z y) (h2 : ∀ x ∈ W, M x z = M' x z) :
    tc M z W c = tc M' z W c := by
  unfold tc gk
  have e1 : (0 : ZMod 4) + 1 = 1 := by decide
  have e2 : (2 : ZMod 4) + 1 = 3 := by decide
  have e3 : (1 : ZMod 4) + 1 = 2 := by decide
  have e4 : (3 : ZMod 4) + 1 = 0 := by decide
  congr 1
  · congr 1
    · congr 1
      · refine bv_congr _ _ fun x hx y hy => ?_
        rw [mem_cls] at hy
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact h1 y hy.1
        · rw [mem_cls] at hx
          exact h x hx.1 y hy.1 (by rw [hx.2, hy.2, e1])
      · refine bv_congr _ _ fun x hx y hy => ?_
        rw [mem_cls] at hx hy
        exact h x hx.1 y hy.1 (by rw [hx.2, hy.2, e3])
    · refine bv_congr _ _ fun x hx y hy => ?_
      rw [mem_cls] at hx hy
      exact h x hx.1 y hy.1 (by rw [hx.2, hy.2, e2])
  · refine bv_congr _ _ fun x hx y hy => ?_
    rw [mem_cls] at hx
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact h2 x hx.1
    · rw [mem_cls] at hy
      exact h x hx.1 y hy.1 (by rw [hx.2, hy.2, e4])

/-- The reflection of the classes. -/
lemma tc_neg {M : V → V → ZMod 2} {z : V} (hM : Val M z) {W : Finset V} (hz : z ∉ W)
    (c : V → ZMod 4) : tc M z W (fun v => -c v) = tc M z W c := by
  have b1 : -(0 : ZMod 4) = 0 := by decide
  have b2 : -(1 : ZMod 4) = 3 := by decide
  have b3 : -(2 : ZMod 4) = 2 := by decide
  have b4 : -(3 : ZMod 4) = 1 := by decide
  unfold tc gk
  simp only [cls_neg, b1, b2, b3, b4]
  have hzc : ∀ i, ∀ y ∈ cls W c i, z ≠ y := fun i y hy h' => hz (h' ▸ Finset.filter_subset _ _ hy)
  have h0 : ∀ j, (0 : ZMod 4) ≠ j → bv M (insert z (cls W c 0)) (cls W c j) =
      bv M (cls W c j) (insert z (cls W c 0)) := by
    intro j hj
    refine bv_comm M fun x hx y hy => hM.tour x y ?_
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hzc j y hy
    · exact cls_ne hj hx hy
  have h1 : ∀ i j : ZMod 4, i ≠ j → bv M (cls W c i) (cls W c j) =
      bv M (cls W c j) (cls W c i) := fun i j hij =>
    bv_comm M fun x hx y hy => hM.tour x y (cls_ne hij hx hy)
  rw [h0 3 (by decide), h0 1 (by decide), h1 3 2 (by decide), h1 2 1 (by decide)]
  ring

/-- The sizes of the classes if the product is not zero. -/
lemma sizes_of_gk {M : V → V → ZMod 2} {z : V} {C₀ C₁ C₂ C₃ : Finset V} (hz : z ∉ C₀)
    (h : gk M z C₀ C₁ C₂ C₃ ≠ 0) : #C₀ + 1 = #C₁ ∧ #C₁ = #C₂ ∧ #C₂ = #C₃ := by
  unfold gk at h
  have h' := left_ne_zero_of_mul h
  have h3 := card_eq_of_bv (right_ne_zero_of_mul h')
  have h'' := left_ne_zero_of_mul h'
  have h2 := card_eq_of_bv (right_ne_zero_of_mul h'')
  have h1 := card_eq_of_bv (left_ne_zero_of_mul h'')
  rw [Finset.card_insert_of_notMem hz] at h1
  exact ⟨h1, h2, h3⟩

lemma tc_neg_ne {M : V → V → ZMod 2} {z : V} {W : Finset V} (hz : z ∉ W) {c : V → ZMod 4}
    (h : tc M z W c ≠ 0) : (fun v => -c v) ≠ c := by
  intro heq
  obtain ⟨h1, _, _⟩ := sizes_of_gk (fun h' => hz (Finset.filter_subset _ _ h')) h
  obtain ⟨v, hv⟩ : (cls W c 1).Nonempty := Finset.card_pos.1 (by omega)
  rw [mem_cls] at hv
  have h2 := congrFun heq v
  rw [hv.2] at h2
  exact absurd h2 (by decide)

end Cycle

/-! ### The number modulo four -/

section Count

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The numbers zero and one modulo four. -/
def li (x : ZMod 2) : ZMod 4 := if x = 1 then 1 else 0

lemma li_add : ∀ x y : ZMod 2, li x + li y = li (x + y) + 2 * li (x * y) := by decide

lemma red_li : ∀ x : ZMod 2, red (li x) = x := by decide

/-- The number of the good cycles of four classes with `z` in the class `0`, modulo four. -/
noncomputable def AA (M : V → V → ZMod 2) (z : V) (W : Finset V) : ZMod 4 :=
  ∑ c ∈ Cl W, li (tc M z W c)

omit [DecidableEq V] [Fintype V] in
lemma neg_Cl_aux {W : Finset V} {c : V → ZMod 4} (h : ∀ v, v ∉ W → c v = 0) :
    ∀ v, v ∉ W → (fun v => -c v) v = 0 := by
  intro v hv
  change -c v = 0
  rw [h v hv, neg_zero]

lemma sum_neg_zero (W : Finset V) (f : (V → ZMod 4) → ZMod 2)
    (h : ∀ c, f (fun v => -c v) = f c) (h' : ∀ c, f c ≠ 0 → (fun v => -c v) ≠ c) :
    ∑ c ∈ Cl W, f c = 0 := by
  refine Finset.sum_involution (fun c _ => fun v => -c v) ?_ ?_ ?_ ?_
  · intro c _
    rw [h c]; exact CharTwo.add_self_eq_zero _
  · intro c _ hne; exact h' c hne
  · intro c hc
    rw [mem_Cl] at hc ⊢
    exact neg_Cl_aux hc
  · intro c _; funext v; exact neg_neg _

/-- **The number does not change modulo four if one arc is reversed.** -/
theorem AA_flip {M : V → V → ZMod 2} {z p q : V} (hM : Val M z) (hp : p ≠ z) (hq : q ≠ z)
    (hpq : p ≠ q) {W : Finset V} (hz : z ∉ W) (hqW : q ∈ W) (hW : #W % 4 = 3) :
    AA (fl M p q) z W = AA M z W := by
  have hM' := hM.flip hp hq hpq
  set M' := fl M p q with hM'def
  -- twice the number is zero
  have h1 : 2 * AA M z W = 2 * 0 := by
    apply two_mul_eq
    unfold AA
    rw [map_sum, map_zero]
    simp only [red_li]
    exact sum_neg_zero W _ (tc_neg hM hz) fun c h => tc_neg_ne hz h
  have h2 : 2 * ∑ c ∈ Cl W, li (tc M z W c * tc M' z W c) = 2 * 0 := by
    apply two_mul_eq
    rw [map_sum, map_zero]
    simp only [red_li]
    refine sum_neg_zero W _ (fun c => ?_) fun c h => tc_neg_ne hz (left_ne_zero_of_mul h)
    rw [tc_neg hM hz, tc_neg hM' hz]
  -- the difference
  set G : (V → ZMod 4) → ZMod 4 := fun c => li (tc M z W c + tc M' z W c) with hG
  have hGneg : ∀ c, G (fun v => -c v) = G c := by
    intro c
    simp only [hG]
    rw [tc_neg hM hz, tc_neg hM' hz]
  have h3 : ∑ c ∈ Cl W with c q = c p + 1, (tc M z W c + tc M' z W c) = 0 := by
    have h4 : ∑ c ∈ Cl W with c q = c p + 1, (tc M z W c + tc M' z W c) =
        F (fun x y => if y = q then (if x = p then 1 else 0) else M x y) W
          [(0, fun y => if y = q then 0 else 1, 0), (1, fun y => if y = q then 0 else 1, 0),
            (2, fun y => if y = q then 0 else 1, 0)] {1, 2, 3} := by
      unfold F
      rw [Finset.sum_congr rfl fun c hc =>
        tc_flip hM hp hq hpq hz hqW c (Finset.mem_filter.1 hc).2]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hc' => ?_
      have h5 : ¬(c q = c p + 1) := fun h => hc' (Finset.mem_filter.2 ⟨hc, h⟩)
      refine per_zero_of_col (a := Sum.inl q) (Finset.inl_mem_disjSum.2 hqW) fun ρ hρ => ?_
      rw [rows_eq, List.mem_map] at hρ
      obtain ⟨i, _, rfl⟩ := hρ
      rcases i with a | x
      · simp [rowfun, rowOf]
      · simp only [rowfun, Sum.elim_inr, rowOf, Sum.elim_inl, ite_true]
        split_ifs with h6 h7
        · exact absurd (h7 ▸ h6) h5
        · rfl
        · rfl
    rw [h4, F_flip _ W hW]
  have h4 : ∑ c ∈ Cl W, G c = 2 * ∑ c ∈ Cl W with c q = c p + 1, G c := by
    rw [← Finset.sum_filter_add_sum_filter_not (Cl W) (fun c => c q = c p + 1) G, two_mul]
    congr 1
    have h5 : ∑ c ∈ Cl W with ¬(c q = c p + 1), G c = ∑ c ∈ Cl W with c p = c q + 1, G c := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨hc.1, fun h6 => ?_⟩
        have h7 : (2 : ZMod 4) = 0 := by linear_combination -h6 - hc.2
        exact absurd h7 (by decide)
      · intro c hc hc'
        rw [Finset.mem_filter] at hc hc'
        have h6 : ¬(c p = c q + 1) := fun h => hc' ⟨hc.1, h⟩
        have h7 : tc M z W c = tc M' z W c := by
          refine tc_congr hz ?_ ?_ ?_
          · intro x _ y _ hxy
            rw [hM'def]
            unfold fl
            rw [ite_eq_right]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hc.2 hxy
            · exact h6 hxy
          · intro y _
            rw [hM'def]
            unfold fl
            rw [ite_eq_right]
            rintro (⟨h8, _⟩ | ⟨h8, _⟩)
            · exact hp h8.symm
            · exact hq h8.symm
          · intro x _
            rw [hM'def]
            unfold fl
            rw [ite_eq_right]
            rintro (⟨_, h8⟩ | ⟨_, h8⟩)
            · exact hq h8.symm
            · exact hp h8.symm
        simp only [hG, h7, CharTwo.add_self_eq_zero]
        decide
    rw [h5]
    refine Finset.sum_nbij' (fun c v => -c v) (fun c v => -c v) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨neg_Cl_aux hc.1, ?_⟩
      change -c q = -c p + 1
      rw [hc.2]; ring
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨neg_Cl_aux hc.1, ?_⟩
      change -c p = -c q + 1
      rw [hc.2]; ring
    · intro c _; funext v; exact neg_neg _
    · intro c _; funext v; exact neg_neg _
    · intro c _; exact (hGneg c).symm
  have h5 : 2 * ∑ c ∈ Cl W with c q = c p + 1, G c = 2 * 0 := by
    apply two_mul_eq
    rw [map_sum, map_zero]
    simp only [hG, red_li]
    exact h3
  have h6 : AA M z W + AA M' z W = 0 := by
    unfold AA
    rw [← Finset.sum_add_distrib]
    simp only [li_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    change ∑ c ∈ Cl W, G c + 2 * 0 = 0
    rw [h4, h5]; ring
  linear_combination h6 - h1

/-- We may assume that a second vertex `p` is a sink of all other vertices. -/
theorem exists_two_sinks {M : V → V → ZMod 2} {z p : V} (hM : Val M z) (hp : p ≠ z)
    {W : Finset V} (hz : z ∉ W) (hW : #W % 4 = 3) (Q : Finset V) (hQ : Q ⊆ W) (hpQ : p ∉ Q) :
    ∃ M' : V → V → ZMod 2, Val M' z ∧ (∀ q ∈ Q, M' q p = 1) ∧ AA M' z W = AA M z W := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨M, hM, by simp, rfl⟩
  | insert q Q hq ih =>
    obtain ⟨M', h1, h2, h3⟩ := ih ((Finset.subset_insert _ _).trans hQ)
      fun h => hpQ (Finset.mem_insert_of_mem h)
    have hqW : q ∈ W := hQ (Finset.mem_insert_self _ _)
    have hqz : q ≠ z := fun h => hz (h ▸ hqW)
    have hpq : p ≠ q := fun h => hpQ (h ▸ Finset.mem_insert_self _ _)
    by_cases h4 : M' q p = 1
    · refine ⟨M', h1, ?_, h3⟩
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact h4
      · exact h2 x hx
    · refine ⟨fl M' p q, h1.flip hp hqz hpq, ?_, by rw [AA_flip h1 hp hqz hpq hz hqW hW, h3]⟩
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · unfold fl
        rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
        have h5 : ∀ x : ZMod 2, x ≠ 1 → x + 1 = 1 := by decide
        exact h5 _ h4
      · unfold fl
        rw [ite_eq_right, h2 x hx]
        rintro (⟨h5, h6⟩ | ⟨h5, _⟩)
        · exact hpq h6
        · exact hq (h5 ▸ hx)

end Count

end TournamentParity
