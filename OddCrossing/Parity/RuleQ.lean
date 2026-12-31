import OddCrossing.Parity.Blocks

/-! **The rule Q has a solution in every tournament with `4 * s + 2` vertices**, `s ≥ 1`. If there was no solution, then the count modulo four would
be zero, because of the symmetries of the four classes. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset OddCrossing
open scoped Classical

section Bridge

variable {V : Type}

/-- The matrix of a relation over `ZMod 2`. -/
noncomputable def mat (L : V → V → Prop) (x y : V) : ZMod 2 := if L x y then 1 else 0

lemma matchingCount_eq (L : V → V → Prop) (X Y : Finset V) :
    (matchingCount L X Y : ZMod 2) = eqSum (mat L) X Y := by
  unfold matchingCount eqSum mat
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_boole]
  simp

/-- `pairValue` is the value of a pair for this matrix. -/
lemma pairValue_eq (L : V → V → Prop) (hL : IsTournament L) (X Y : Finset V)
    (hd : Disjoint X Y) : pairValue L X Y = bv (mat L) X Y := by
  unfold pairValue bv
  rw [matchingCount_eq, matchingCount_eq, per_eq_eqSum, per_eq_eqSum]
  congr 1
  rw [eqSum_symm]
  unfold eqSum
  refine Finset.sum_congr rfl fun φ _ => Finset.prod_congr rfl fun a _ => ?_
  have hne : (φ a).1 ≠ a.1 := fun h => Finset.disjoint_left.1 hd a.2 (h ▸ (φ a).2)
  have h := hL _ _ hne
  change mat L (φ a).1 a.1 = mat L a.1 (φ a).1 + 1
  unfold mat
  by_cases h1 : L (φ a).1 a.1
  · rw [ite_eq_left h1, ite_eq_right (h.1 h1), zero_add]
  · have h2 : L a.1 (φ a).1 := by
      by_contra h3; exact h1 (h.2 h3)
    rw [ite_eq_right h1, ite_eq_left h2]; decide

lemma card_eq_of_pairValue {L : V → V → Prop} {X Y : Finset V} (h : pairValue L X Y ≠ 0) :
    #X = #Y := by
  by_contra hne
  apply h
  have h1 : matchingCount L X Y = 0 := by
    unfold matchingCount
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun φ => hne ?_⟩
    have := Fintype.card_congr φ.1
    simpa using this
  have h2 : matchingCount L Y X = 0 := by
    unfold matchingCount
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun φ => hne ?_⟩
    have := Fintype.card_congr φ.1
    simpa using this.symm
  unfold pairValue
  rw [h1, h2]
  simp

/-- The first summand of the rule Q. -/
noncomputable def tt (L : V → V → Prop) (X₀ X₁ X₂ X₃ : Finset V) (k z : V) : ZMod 2 :=
  pairValue L (insert k X₀) (insert z X₁) * pairValue L (insert k X₂) (insert z X₃) *
      pairValue L X₀ X₃ * pairValue L X₂ X₁

lemma ruleQ_eq (L : V → V → Prop) (X₀ X₁ X₂ X₃ : Finset V) (k z : V) :
    ruleQ L X₀ X₁ X₂ X₃ k z = tt L X₀ X₁ X₂ X₃ k z + tt L X₀ X₃ X₂ X₁ k z := rfl

lemma tt_swap (L : V → V → Prop) (X₀ X₁ X₂ X₃ : Finset V) (k z : V) :
    tt L X₂ X₁ X₀ X₃ k z = tt L X₀ X₃ X₂ X₁ k z := by
  unfold tt; ring

lemma sizes_of_tt {L : V → V → Prop} {X₀ X₁ X₂ X₃ : Finset V} {k z : V}
    (hk₀ : k ∉ X₀) (hz₁ : z ∉ X₁) (h : tt L X₀ X₁ X₂ X₃ k z ≠ 0) :
    #X₀ = #X₁ ∧ #X₀ = #X₃ ∧ #X₂ = #X₁ := by
  unfold tt at h
  have h4 := card_eq_of_pairValue (right_ne_zero_of_mul h)
  have h' := left_ne_zero_of_mul h
  have h3 := card_eq_of_pairValue (right_ne_zero_of_mul h')
  have h1 := card_eq_of_pairValue (left_ne_zero_of_mul (left_ne_zero_of_mul h'))
  rw [Finset.card_insert_of_notMem hk₀, Finset.card_insert_of_notMem hz₁] at h1
  exact ⟨by omega, h3, h4⟩

end Bridge

lemma red_lift : ∀ x : ZMod 2, red (if x = 1 then 1 else 0) = x := by decide

set_option maxHeartbeats 800000 in
/-- **The rule Q has a solution in every tournament with `4 * s + 2` vertices.** -/
theorem exists_ruleQ {V : Type} [Fintype V] (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 4 * s + 2)
    (L : V → V → Prop) (hL : IsTournament L) :
    ∃ (X₀ X₁ X₂ X₃ : Finset V) (k₁ k₂ : V), FourClasses s X₀ X₁ X₂ X₃ ∧ k₁ ≠ k₂ ∧
      (k₁ ∉ X₀ ∧ k₁ ∉ X₁ ∧ k₁ ∉ X₂ ∧ k₁ ∉ X₃) ∧ (k₂ ∉ X₀ ∧ k₂ ∉ X₁ ∧ k₂ ∉ X₂ ∧ k₂ ∉ X₃) ∧
      ruleQ L X₀ X₁ X₂ X₃ k₁ k₂ = 1 := by
  by_contra hno
  have hno' : ∀ (X₀ X₁ X₂ X₃ : Finset V) (k₁ k₂ : V), FourClasses s X₀ X₁ X₂ X₃ → k₁ ≠ k₂ →
      (k₁ ∉ X₀ ∧ k₁ ∉ X₁ ∧ k₁ ∉ X₂ ∧ k₁ ∉ X₃) → (k₂ ∉ X₀ ∧ k₂ ∉ X₁ ∧ k₂ ∉ X₂ ∧ k₂ ∉ X₃) →
      ruleQ L X₀ X₁ X₂ X₃ k₁ k₂ = 0 := by
    intro X₀ X₁ X₂ X₃ k₁ k₂ h1 h2 h3 h4
    have h5 : ruleQ L X₀ X₁ X₂ X₃ k₁ k₂ ≠ 1 := fun h => hno ⟨X₀, X₁, X₂, X₃, k₁, k₂, h1, h2, h3, h4, h⟩
    have h6 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact h6 _ h5
  -- the sink
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨z⟩ := hne
  set W : Finset V := univ.erase z with hWdef
  have hW : #W = 4 * s + 1 := by
    rw [hWdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV]; rfl
  set a : V → ZMod 2 := fun u => if u = z then 0 else 1 + mat L u z with ha
  set Ts : V → V → ZMod 2 := fun x y => mat L x y + a x + a y with hTs
  have hsink : ∀ x, x ≠ z → Ts x z = 1 := by
    intro x hx
    simp only [hTs, ha, ite_eq_right hx, ite_true, add_zero]
    have := CharTwo.add_self_eq_zero (mat L x z)
    linear_combination this
  set T : V → V → ZMod 4 := fun x y => if Ts x y = 1 then 1 else 0 with hTdef
  have hred : ∀ x y, red (T x y) = Ts x y := fun x y => red_lift (Ts x y)
  have hsum : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → red (T x y) + red (T y x) = 1 := by
    intro x _ y _ hxy
    rw [hred, hred]
    have h1 : mat L x y + mat L y x = 1 := by
      unfold mat
      have h := hL x y hxy
      by_cases h2 : L y x
      · rw [ite_eq_left h2, ite_eq_right (fun h3 => (h.1 h3) h2), zero_add]
      · rw [ite_eq_right h2, ite_eq_left (h.2 h2), add_zero]
    simp only [hTs]
    have h2 := CharTwo.add_self_eq_zero (a x + a y)
    linear_combination h1 + h2
  have htot := total T W hsum s hs hW
  have hzero : ∀ k ∈ W, F T (W.erase k)
      [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ = 0 := by
    intro k hk
    have hkz : k ≠ z := Finset.ne_of_mem_erase hk
    set Y := W.erase k with hY
    have hYc : #Y = 4 * s := by rw [hY, Finset.card_erase_of_mem hk, hW]; rfl
    have hkY : k ∉ Y := Finset.notMem_erase k W
    have hzY : z ∉ Y := fun h => Finset.notMem_erase z univ (Finset.mem_of_mem_erase h)
    obtain ⟨y₀, hy₀⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
    -- the blocks modulo two
    have hcls : ∀ (c : V → ZMod 4) (i : ZMod 4), cls Y c i ⊆ Y := fun c i => Finset.filter_subset _ _
    have hdis : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j → Disjoint (cls Y c i) (cls Y c j) := by
      intro c i j hij
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [mem_cls] at h1 h2
      exact hij (h1.2.symm.trans h2.2)
    have hb1 : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
        red (bl T (T k) 1 (cls Y c i) (cls Y c j)) =
          pairValue L (insert k (cls Y c i)) (insert z (cls Y c j)) := by
      intro c i j hij
      have hkX : k ∉ cls Y c i := fun h => hkY (hcls c i h)
      have hzX : z ∉ cls Y c j := fun h => hzY (hcls c j h)
      have hd : Disjoint (insert k (cls Y c i)) (insert z (cls Y c j)) := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, fun h => hzY (hcls c i h), hdis c i j hij⟩
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hkz h
        · exact hkY (hcls c j h)
      rw [pairValue_eq L hL _ _ hd, ← bv_switch (mat L) a,
        ← per_sink Ts k z (cls Y c i) (cls Y c j) hkX hzX]
      · unfold bl
        rw [map_per, List.map_cons, List.map_map]
        refine per_cons_congr _ _ _ _ _ _ ?_ ?_
        · rintro (y | y) _
          · exact hred k y
          · simp
        · rintro x _ (y | y) _
          · exact hred x y
          · simp
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hsink _ hkz
        · exact hsink x fun h => hzY (h ▸ hcls c i hx)
    have hb2 : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
        red (bl T (fun _ => 1) 0 (cls Y c i) (cls Y c j)) =
          pairValue L (cls Y c i) (cls Y c j) := by
      intro c i j hij
      rw [pairValue_eq L hL _ _ (hdis c i j hij), ← bv_switch (mat L) a, ← per_border Ts]
      unfold bl
      rw [map_per, List.map_cons, List.map_map]
      refine per_cons_congr _ _ _ _ _ _ ?_ ?_
      · rintro (y | y) _ <;> simp
      · rintro x _ (y | y) _
        · exact hred x y
        · simp
    set n : (V → ZMod 4) → ZMod 4 := fun c =>
      bl T (T k) 1 (cls Y c 0) (cls Y c 1) * bl T (T k) 1 (cls Y c 2) (cls Y c 3) *
        bl T (fun _ => 1) 0 (cls Y c 1) (cls Y c 2) * bl T (fun _ => 1) 0 (cls Y c 3) (cls Y c 0)
      with hn
    have hFn : F T Y [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ =
        ∑ c ∈ Cl Y, n c := by
      unfold F
      exact Finset.sum_congr rfl fun c _ => summand_eq T Y c (T k) (fun _ => 1) 1 0
    have hrn : ∀ c, red (n c) =
        tt L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3) k z := by
      intro c
      simp only [hn, map_mul]
      rw [hb1 c 0 1 (by decide), hb1 c 2 3 (by decide), hb2 c 1 2 (by decide),
        hb2 c 3 0 (by decide)]
      unfold tt
      rw [pairValue_comm L (cls Y c 1) (cls Y c 2), pairValue_comm L (cls Y c 3) (cls Y c 0)]
      ring
    -- the sizes of the classes
    have hcard : ∀ c : V → ZMod 4,
        #(cls Y c 0) + #(cls Y c 1) + #(cls Y c 2) + #(cls Y c 3) = 4 * s := by
      intro c
      rw [← hYc, ← Finset.length_toList Y, (toList_split Y c).length_eq]
      simp only [List.length_append, Finset.length_toList]
      ring
    have hkc : ∀ (c : V → ZMod 4) (i : ZMod 4), k ∉ cls Y c i := fun c i h => hkY (hcls c i h)
    have hzc : ∀ (c : V → ZMod 4) (i : ZMod 4), z ∉ cls Y c i := fun c i h => hzY (hcls c i h)
    have hsz : ∀ c : V → ZMod 4,
        (tt L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3) k z ≠ 0 ∨
          tt L (cls Y c 0) (cls Y c 3) (cls Y c 2) (cls Y c 1) k z ≠ 0) →
        #(cls Y c 0) = s ∧ #(cls Y c 1) = s ∧ #(cls Y c 2) = s ∧ #(cls Y c 3) = s := by
      intro c h
      have h1 := hcard c
      rcases h with h | h
      · obtain ⟨h2, h3, h4⟩ := sizes_of_tt (hkc c 0) (hzc c 1) h
        omega
      · obtain ⟨h2, h3, h4⟩ := sizes_of_tt (hkc c 0) (hzc c 3) h
        omega
    -- the two products in the rule Q
    have hQ : ∀ c : V → ZMod 4, tt L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3) k z +
        tt L (cls Y c 0) (cls Y c 3) (cls Y c 2) (cls Y c 1) k z = 0 := by
      intro c
      by_cases h : (tt L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3) k z ≠ 0 ∨
          tt L (cls Y c 0) (cls Y c 3) (cls Y c 2) (cls Y c 1) k z ≠ 0)
      · obtain ⟨h0, h1, h2, h3⟩ := hsz c h
        rw [← ruleQ_eq]
        exact hno' _ _ _ _ k z ⟨h0, h1, h2, h3, hdis c 0 1 (by decide), hdis c 0 2 (by decide),
          hdis c 0 3 (by decide), hdis c 1 2 (by decide), hdis c 1 3 (by decide),
          hdis c 2 3 (by decide)⟩ hkz ⟨hkc c 0, hkc c 1, hkc c 2, hkc c 3⟩
          ⟨hzc c 0, hzc c 1, hzc c 2, hzc c 3⟩
      · push Not at h
        rw [h.1, h.2, add_zero]
    rw [hFn]
    -- the classes after a rotation and a reflection
    have hsh : ∀ (c : V → ZMod 4) (i : ZMod 4),
        cls Y (fun v => if v ∈ Y then c v + 2 else 0) i = cls Y c (i + 2) := by
      intro c i
      ext v
      rw [mem_cls, mem_cls]
      constructor
      · rintro ⟨h1, h2⟩
        rw [ite_eq_left h1] at h2
        refine ⟨h1, ?_⟩
        rw [← h2]
        have : (4 : ZMod 4) = 0 := by decide
        linear_combination (-1 : ZMod 4) * this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [ite_eq_left h1, h2]
        have : (4 : ZMod 4) = 0 := by decide
        linear_combination this
    have hng : ∀ (c : V → ZMod 4) (i : ZMod 4), cls Y (fun v => -c v) i = cls Y c (-i) := by
      intro c i
      ext v
      rw [mem_cls, mem_cls, neg_eq_iff_eq_neg]
    have hrf : ∀ (c : V → ZMod 4) (i : ZMod 4),
        cls Y (fun v => if v ∈ Y then 2 - c v else 0) i = cls Y c (2 - i) := by
      intro c i
      ext v
      rw [mem_cls, mem_cls]
      constructor
      · rintro ⟨h1, h2⟩
        rw [ite_eq_left h1] at h2
        exact ⟨h1, by rw [← h2]; ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [ite_eq_left h1, h2]; ring⟩
    have a1 : (0 : ZMod 4) + 2 = 2 := by decide
    have a2 : (1 : ZMod 4) + 2 = 3 := by decide
    have a3 : (2 : ZMod 4) + 2 = 0 := by decide
    have a4 : (3 : ZMod 4) + 2 = 1 := by decide
    have b1 : -(0 : ZMod 4) = 0 := by decide
    have b2 : -(1 : ZMod 4) = 3 := by decide
    have b3 : -(2 : ZMod 4) = 2 := by decide
    have b4 : -(3 : ZMod 4) = 1 := by decide
    have c1 : (2 : ZMod 4) - 0 = 2 := by decide
    have c2 : (2 : ZMod 4) - 1 = 1 := by decide
    have c3 : (2 : ZMod 4) - 2 = 0 := by decide
    have c4 : (2 : ZMod 4) - 3 = 3 := by decide
    refine sum_symm4 Y y₀ hy₀ n ?_ ?_ ?_ ?_ ?_
    · intro c _
      simp only [hn, hsh, a1, a2, a3, a4]
      ring
    · intro c _
      rw [hrn, hrn]
      simp only [hng, b1, b2, b3, b4]
      exact hQ c
    · intro c _ h heq
      rw [hrn] at h
      obtain ⟨_, h1, _, _⟩ := hsz c (Or.inl h)
      obtain ⟨v, hv⟩ : (cls Y c 1).Nonempty := Finset.card_pos.1 (by omega)
      rw [mem_cls] at hv
      have h2 := congrFun heq v
      rw [hv.2] at h2
      exact absurd h2 (by decide)
    · intro c _
      rw [hrn, hrn]
      simp only [hrf, c1, c2, c3, c4]
      rw [tt_swap L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3)]
      exact hQ c
    · intro c _ h heq
      rw [hrn] at h
      obtain ⟨h0, _, _, _⟩ := hsz c (Or.inl h)
      obtain ⟨v, hv⟩ : (cls Y c 0).Nonempty := Finset.card_pos.1 (by omega)
      rw [mem_cls] at hv
      have h2 := congrFun heq v
      simp only [ite_eq_left hv.1, hv.2] at h2
      exact absurd h2 (by decide)
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at htot
  exact absurd htot (by decide)

end TournamentParity

