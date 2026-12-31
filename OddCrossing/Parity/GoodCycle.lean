import OddCrossing.Parity.Reversal

/-! **Every tournament with `4 * s` vertices has a cycle of four classes with `s` vertices for which all four values are one**, `s ≥ 1`. With two sinks
the number of these divisions is two modulo four. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Final

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
lemma cls_update {W : Finset V} {p : V} (hp : p ∈ W) (c : V → ZMod 4) (a i : ZMod 4) :
    cls W (Function.update c p a) i =
      if i = a then insert p (cls (W.erase p) c i) else cls (W.erase p) c i := by
  ext v
  rw [mem_cls]
  by_cases hv : v = p
  · subst hv
    rw [Function.update_self]
    split_ifs with h
    · simp [hp, h]
    · rw [mem_cls]
      constructor
      · rintro ⟨_, h2⟩; exact absurd h2.symm h
      · rintro ⟨h2, _⟩; exact absurd h2 (Finset.notMem_erase _ _)
  · rw [Function.update_of_ne hv]
    split_ifs with h
    · rw [Finset.mem_insert, mem_cls, Finset.mem_erase]; tauto
    · rw [mem_cls, Finset.mem_erase]; tauto

/-- **The number for two sinks** is two modulo four. -/
theorem AA_two_sinks {M : V → V → ZMod 2} {z p : V} (hM : Val M z) (hp : p ≠ z) {W : Finset V}
    (hz : z ∉ W) (hpW : p ∈ W) (hMp : ∀ x ∈ W.erase p, M x p = 1) (s : ℕ) (hs : 2 ≤ s)
    (hW : #W = 4 * s - 1) : AA M z W = 2 := by
  set W' := W.erase p with hW'
  have hW'c : #W' = 4 * s - 2 := by rw [hW', Finset.card_erase_of_mem hpW, hW]; omega
  have hzW' : z ∉ W' := fun h => hz (Finset.mem_of_mem_erase h)
  have hpW' : p ∉ W' := Finset.notMem_erase p W
  have hMp' : ∀ y ∈ W', M p y = 0 := by
    intro y hy
    have h1 := hM.tour p y (fun h => hpW' (h ▸ hy))
    rw [hMp y hy] at h1
    linear_combination h1
  have hzc : ∀ (c : V → ZMod 4) (i : ZMod 4), z ∉ cls W' c i :=
    fun c i h => hzW' (Finset.filter_subset _ _ h)
  have hpc : ∀ (c : V → ZMod 4) (i : ZMod 4), p ∉ cls W' c i :=
    fun c i h => hpW' (Finset.filter_subset _ _ h)
  have hsub : ∀ (c : V → ZMod 4) (i : ZMod 4) (x : V), x ∈ cls W' c i → x ∈ W' :=
    fun c i x h => Finset.filter_subset _ _ h
  -- the class of `p`
  have hsplit : ∀ a : ZMod 4, ∑ c ∈ Cl W with c p = a, li (tc M z W c) =
      ∑ c ∈ Cl W', li (tc M z W (Function.update c p a)) := by
    intro a
    rw [Finset.sum_filter]
    exact sum_Cl_split hpW a fun c => li (tc M z W c)
  -- the symmetries of the values
  have htw : ∀ (c : V → ZMod 4) (i j : ZMod 4), bv M (insert p (cls W' c i)) (cls W' c j) =
      bv M (insert z (cls W' c i)) (cls W' c j) := by
    intro c i j
    refine bv_twin M (hpc c i) (hzc c i) fun y hy => ?_
    rw [hMp' y (hsub c j y hy), hM.row fun h => hzc c j (h ▸ hy)]
  have hcz : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
      bv M (cls W' c j) (insert z (cls W' c i)) = bv M (insert z (cls W' c i)) (cls W' c j) := by
    intro c i j hij
    refine bv_comm M fun x hx y hy => hM.tour x y ?_
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact fun h => hzc c j (h ▸ hx)
    · exact cls_ne (Ne.symm hij) hx hy
  have hcp : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
      bv M (cls W' c j) (insert p (cls W' c i)) = bv M (insert z (cls W' c i)) (cls W' c j) := by
    intro c i j hij
    rw [← htw]
    refine bv_comm M fun x hx y hy => hM.tour x y ?_
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact fun h => hpc c j (h ▸ hx)
    · exact cls_ne (Ne.symm hij) hx hy
  -- `p` in the class `0`
  have a0 : ∑ c ∈ Cl W with c p = 0, li (tc M z W c) = 0 := by
    rw [hsplit 0]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h1 : tc M z W (Function.update c p 0) = 0 := by
      unfold tc gk
      rw [bv_two_sinks M (z := z) (p := p) (Ne.symm hp) (X := cls W (Function.update c p 0) 3)
        (Finset.mem_insert_self _ _), mul_zero]
      · rw [cls_update hpW, ite_eq_left rfl]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · intro x hx
        exact hM.sink x fun h => hz (h ▸ Finset.filter_subset _ _ hx)
      · intro x hx
        rw [cls_update hpW, ite_eq_right (by decide)] at hx
        exact hMp x (hsub c 3 x hx)
    rw [h1]; decide
  -- `p` in the class `2`
  have hg2 : ∀ c, tc M z W (Function.update c p 2) =
      bv M (insert z (cls W' c 0)) (cls W' c 1) * bv M (insert z (cls W' c 2)) (cls W' c 1) *
        bv M (insert z (cls W' c 2)) (cls W' c 3) * bv M (insert z (cls W' c 0)) (cls W' c 3) := by
    intro c
    unfold tc gk
    rw [cls_update hpW, cls_update hpW, cls_update hpW, cls_update hpW, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
    rw [hcp c 2 1 (by decide), htw c 2 3, hcz c 0 3 (by decide)]
  have hsz2 : ∀ c, tc M z W (Function.update c p 2) ≠ 0 →
      #(cls W' c 0) + 1 = s ∧ #(cls W' c 1) = s := by
    intro c h
    have h1 : #(cls W' c 0) + #(cls W' c 1) + #(cls W' c 2) + #(cls W' c 3) = 4 * s - 2 := by
      rw [← hW'c, ← Finset.length_toList W', (toList_split W' c).length_eq]
      simp only [List.length_append, Finset.length_toList]
      ring
    rw [hg2] at h
    have h' := left_ne_zero_of_mul h
    have h'' := left_ne_zero_of_mul h'
    have e4 := card_eq_of_bv (right_ne_zero_of_mul h)
    have e3 := card_eq_of_bv (right_ne_zero_of_mul h')
    have e2 := card_eq_of_bv (right_ne_zero_of_mul h'')
    have e1 := card_eq_of_bv (left_ne_zero_of_mul h'')
    rw [Finset.card_insert_of_notMem (hzc c _)] at e1 e2 e3 e4
    omega
  obtain ⟨y₀, hy₀⟩ : W'.Nonempty := Finset.card_pos.1 (by omega)
  have a2 : ∑ c ∈ Cl W with c p = 2, li (tc M z W c) = 0 := by
    rw [hsplit 2]
    have u1 : (0 : ZMod 4) + 2 = 2 := by decide
    have u2 : (1 : ZMod 4) + 2 = 3 := by decide
    have u3 : (2 : ZMod 4) + 2 = 0 := by decide
    have u4 : (3 : ZMod 4) + 2 = 1 := by decide
    have b1 : -(0 : ZMod 4) = 0 := by decide
    have b2 : -(1 : ZMod 4) = 3 := by decide
    have b3 : -(2 : ZMod 4) = 2 := by decide
    have b4 : -(3 : ZMod 4) = 1 := by decide
    have c1 : (2 : ZMod 4) - 0 = 2 := by decide
    have c2 : (2 : ZMod 4) - 1 = 1 := by decide
    have c3 : (2 : ZMod 4) - 2 = 0 := by decide
    have c4 : (2 : ZMod 4) - 3 = 3 := by decide
    refine sum_symm4 W' y₀ hy₀ (fun c => li (tc M z W (Function.update c p 2))) ?_ ?_ ?_ ?_ ?_
    · intro c _
      simp only [hg2, cls_shift, u1, u2, u3, u4]
      congr 1
      ring
    · intro c _
      simp only [red_li, hg2, cls_neg, b1, b2, b3, b4]
      have := CharTwo.add_self_eq_zero (bv M (insert z (cls W' c 0)) (cls W' c 1) *
        bv M (insert z (cls W' c 2)) (cls W' c 1) *
        bv M (insert z (cls W' c 2)) (cls W' c 3) * bv M (insert z (cls W' c 0)) (cls W' c 3))
      linear_combination this
    · intro c _ h heq
      rw [red_li] at h
      obtain ⟨_, h1⟩ := hsz2 c h
      obtain ⟨v, hv⟩ : (cls W' c 1).Nonempty := Finset.card_pos.1 (by omega)
      rw [mem_cls] at hv
      have h2 := congrFun heq v
      rw [hv.2] at h2
      exact absurd h2 (by decide)
    · intro c _
      simp only [red_li, hg2, cls_refl, c1, c2, c3, c4]
      have := CharTwo.add_self_eq_zero (bv M (insert z (cls W' c 0)) (cls W' c 1) *
        bv M (insert z (cls W' c 2)) (cls W' c 1) *
        bv M (insert z (cls W' c 2)) (cls W' c 3) * bv M (insert z (cls W' c 0)) (cls W' c 3))
      linear_combination this
    · intro c _ h heq
      rw [red_li] at h
      obtain ⟨h1, _⟩ := hsz2 c h
      obtain ⟨v, hv⟩ : (cls W' c 0).Nonempty := Finset.card_pos.1 (by omega)
      rw [mem_cls] at hv
      have h2 := congrFun heq v
      simp only [ite_eq_left hv.1, hv.2] at h2
      exact absurd h2 (by decide)
  -- `p` in the class `3` is the reflection of `p` in the class `1`
  have a3 : ∑ c ∈ Cl W with c p = 3, li (tc M z W c) =
      ∑ c ∈ Cl W with c p = 1, li (tc M z W c) := by
    refine Finset.sum_nbij' (fun c v => -c v) (fun c v => -c v) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨neg_Cl_aux hc.1, ?_⟩
      change -c p = 1
      rw [hc.2]; decide
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨neg_Cl_aux hc.1, ?_⟩
      change -c p = 3
      rw [hc.2]; decide
    · intro c _; funext v; exact neg_neg _
    · intro c _; funext v; exact neg_neg _
    · intro c _; rw [tc_neg hM hz]
  -- `p` in the class `1`
  have a1 : 2 * ∑ c ∈ Cl W with c p = 1, li (tc M z W c) = 2 * 1 := by
    apply two_mul_eq
    rw [hsplit 1, map_sum, map_one]
    simp only [red_li]
    rw [← F_sink M W' (fun x _ y _ hxy => hM.tour x y hxy) (by omega) (by omega)]
    unfold F
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := summand_gen M W' c {0, 2, 3} [(fun _ => 1, 1)] [(fun _ => 1, 0)] [(fun _ => 1, 0)] []
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil]
      at h ⊢
    rw [h, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    rw [blk_both M (hzc c 0) (hpc c 1), blk_row_sink M (hpc c 1), blk_border,
      blk_col_sink M (hzc c 0)]
    · unfold tc gk
      rw [cls_update hpW, cls_update hpW, cls_update hpW, cls_update hpW, ite_eq_right (by decide),
        ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
    · intro x hx
      exact hM.sink x fun h => hzc c 3 (h ▸ hx)
    · intro y hy
      exact hMp' y (hsub c 2 y hy)
    · intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hM.row hp
      · exact hM.row fun h => hzc c 1 (h ▸ hy)
    · intro x hx
      exact hMp x (hsub c 0 x hx)
  unfold AA
  rw [← Finset.sum_fiberwise (Cl W) (fun c => c p) (fun c => li (tc M z W c)), univ4,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, a0, a2, a3]
  linear_combination a1

end Final

/-! ### The theorem -/

section Main

open OddCrossing
open scoped Classical

/-- For four vertices all values are one. -/
lemma pairValue_singleton {V : Type} (L : V → V → Prop) (hL : IsTournament L) {a b : V}
    (hab : a ≠ b) : pairValue L {a} {b} = 1 := by
  rw [pairValue_eq L hL _ _ (by simpa using hab)]
  unfold bv
  simp only [Finset.toList_singleton, List.map_cons, List.map_nil, per_cons, Finset.sum_singleton,
    Finset.erase_singleton, per_nil, ite_true, mul_one]
  have := CharTwo.add_self_eq_zero (mat L a b)
  linear_combination this

/-- **Every tournament with `4 * s` vertices has a cycle of four classes for which all four values are one.** -/
theorem exists_goodCycle {V : Type} [Fintype V] (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 4 * s)
    (L : V → V → Prop) (hL : IsTournament L) :
    ∃ X₀ X₁ X₂ X₃ : Finset V, FourClasses s X₀ X₁ X₂ X₃ ∧
      pairValue L X₀ X₁ = 1 ∧ pairValue L X₁ X₂ = 1 ∧ pairValue L X₂ X₃ = 1 ∧
      pairValue L X₃ X₀ = 1 := by
  rcases Nat.lt_or_ge 1 s with hs2 | hs1
  · -- `s ≥ 2`
    obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    set W : Finset V := univ.erase z with hWdef
    have hW : #W = 4 * s - 1 := by
      rw [hWdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV]
    have hz : z ∉ W := Finset.notMem_erase z univ
    obtain ⟨p, hpW⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
    have hp : p ≠ z := Finset.ne_of_mem_erase hpW
    set a : V → ZMod 2 := fun u => if u = z then 0 else 1 + mat L u z with ha
    set M : V → V → ZMod 2 := fun x y => mat L x y + a x + a y with hMdef
    have hM : Val M z := by
      constructor
      · intro x hx
        simp only [hMdef, ha, ite_eq_right hx, ite_true, add_zero]
        have := CharTwo.add_self_eq_zero (mat L x z)
        linear_combination this
      · intro x y hxy
        have h1 : mat L x y + mat L y x = 1 := by
          unfold mat
          have h := hL x y hxy
          by_cases h2 : L y x
          · rw [ite_eq_left h2, ite_eq_right (fun h3 => (h.1 h3) h2), zero_add]
          · rw [ite_eq_right h2, ite_eq_left (h.2 h2), add_zero]
        simp only [hMdef]
        have h2 := CharTwo.add_self_eq_zero (a x + a y)
        linear_combination h1 + h2
    obtain ⟨M', hM', hsink, hAA⟩ := exists_two_sinks hM hp hz (by omega) (W.erase p)
      (Finset.erase_subset _ _) (Finset.notMem_erase p W)
    have h2 := AA_two_sinks hM' hp hz hpW hsink s hs2 hW
    rw [hAA] at h2
    have h3 : ∃ c ∈ Cl W, li (tc M z W c) ≠ 0 := by
      by_contra hno
      push Not at hno
      unfold AA at h2
      rw [Finset.sum_eq_zero hno] at h2
      exact absurd h2 (by decide)
    obtain ⟨c, _, hc⟩ := h3
    have hc' : tc M z W c ≠ 0 := by
      intro h; rw [h] at hc; exact hc (by decide)
    have hzc : ∀ i, z ∉ cls W c i := fun i h => hz (Finset.filter_subset _ _ h)
    obtain ⟨e1, e2, e3⟩ := sizes_of_gk (hzc 0) hc'
    have hcard : #(cls W c 0) + #(cls W c 1) + #(cls W c 2) + #(cls W c 3) = 4 * s - 1 := by
      rw [← hW, ← Finset.length_toList W, (toList_split W c).length_eq]
      simp only [List.length_append, Finset.length_toList]
      ring
    have hdis : ∀ i j : ZMod 4, i ≠ j → Disjoint (cls W c i) (cls W c j) := fun i j hij =>
      Finset.disjoint_left.2 fun v h1 h2 => cls_ne hij h1 h2 rfl
    have hdis0 : ∀ j : ZMod 4, 0 ≠ j → Disjoint (insert z (cls W c 0)) (cls W c j) := fun j hj =>
      Finset.disjoint_insert_left.2 ⟨hzc j, hdis 0 j hj⟩
    have hone : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hpv : ∀ X Y : Finset V, Disjoint X Y → pairValue L X Y = bv M X Y := by
      intro X Y hd
      rw [pairValue_eq L hL X Y hd]
      exact (bv_switch (mat L) a X Y).symm
    unfold tc gk at hc'
    have k4 := right_ne_zero_of_mul hc'
    have k123 := left_ne_zero_of_mul hc'
    have k3 := right_ne_zero_of_mul k123
    have k12 := left_ne_zero_of_mul k123
    have k2 := right_ne_zero_of_mul k12
    have k1 := left_ne_zero_of_mul k12
    refine ⟨insert z (cls W c 0), cls W c 1, cls W c 2, cls W c 3, ⟨?_, ?_, ?_, ?_,
      hdis0 1 (by decide), hdis0 2 (by decide), hdis0 3 (by decide), hdis 1 2 (by decide),
      hdis 1 3 (by decide), hdis 2 3 (by decide)⟩, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (hzc 0)]; omega
    · omega
    · omega
    · omega
    · rw [hpv _ _ (hdis0 1 (by decide))]; exact hone _ k1
    · rw [hpv _ _ (hdis 1 2 (by decide))]; exact hone _ k2
    · rw [hpv _ _ (hdis 2 3 (by decide))]; exact hone _ k3
    · rw [hpv _ _ (hdis0 3 (by decide)).symm]; exact hone _ k4
  · -- `s = 1`
    have hs' : s = 1 := by omega
    subst hs'
    have e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hV
    have hne : ∀ i j : Fin 4, i ≠ j → e.symm i ≠ e.symm j := fun i j hij h => hij (e.symm.injective h)
    refine ⟨{e.symm 0}, {e.symm 1}, {e.symm 2}, {e.symm 3}, ⟨by simp, by simp, by simp, by simp,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact pairValue_singleton L hL (hne 0 1 (by decide))
    · exact pairValue_singleton L hL (hne 1 2 (by decide))
    · exact pairValue_singleton L hL (hne 2 3 (by decide))
    · exact pairValue_singleton L hL (hne 3 0 (by decide))

end Main

end TournamentParity

