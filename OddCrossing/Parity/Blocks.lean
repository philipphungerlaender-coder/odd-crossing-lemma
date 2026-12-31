import OddCrossing.Parity.Switching
import OddCrossing.Parity.Total
import OddCrossing.Pairing.Value

/-! The product of the four values as one permanent with the blocks of the four classes, and the symmetries of the four classes. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Blocks

variable {V : Type*} [DecidableEq V] {R : Type*} [CommSemiring R]

/-- One block: the rows are a beginning `(ρ, κ)` and the vertices of `X`, and the columns are `X'` and an end. -/
noncomputable def bl (T : V → V → R) (ρ : V → R) (κ : R) (X X' : Finset V) : R :=
  per ((Sum.elim ρ fun _ : Unit => κ) :: X.toList.map fun x => Sum.elim (T x) fun _ : Unit => 1)
    (X'.disjSum {()})

lemma per_cons_congr {α ι : Type*} [DecidableEq α] (ρ σ : α → R) (l : List ι) (f g : ι → α → R)
    (B : Finset α) (h₀ : ∀ y ∈ B, ρ y = σ y) (h : ∀ i ∈ l, ∀ y ∈ B, f i y = g i y) :
    per (ρ :: l.map f) B = per (σ :: l.map g) B := by
  rw [per_cons, per_cons]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h₀ y hy, per_map_congr l f g (B.erase y)
    fun i hi z hz => h i hi z (Finset.mem_of_mem_erase hz)]

/-- The vertices of the class `i`. -/
def cls (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4) : Finset V := Y.filter fun v => c v = i

omit [DecidableEq V] in
lemma mem_cls {Y : Finset V} {c : V → ZMod 4} {i : ZMod 4} {v : V} :
    v ∈ cls Y c i ↔ v ∈ Y ∧ c v = i := Finset.mem_filter

/-- The rows of the block `i`. -/
noncomputable def qrow (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4) (ρ : V → R)
    (κ : R) : List (ZMod 4 × (V → R) × R) :=
  (i, ρ, κ) :: (cls Y c i).toList.map fun x => (c x, T x, 1)

/-- The columns of the block `i`. -/
def ccol (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4) : Finset (V ⊕ ZMod 4) :=
  (cls Y c (i + 1)).disjSum {i}

lemma block_eq (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4) (ρ : V → R) (κ : R) :
    per ((qrow T Y c i ρ κ).map (rowOf c)) (ccol Y c i) =
      bl T ρ κ (cls Y c i) (cls Y c (i + 1)) := by
  have h1 : ccol Y c i = ((cls Y c (i + 1)).disjSum {()}).image
      (Sum.map id fun _ : Unit => i) := by
    ext v
    rcases v with v | v
    · simp [ccol]
    · simp only [ccol, Finset.inr_mem_disjSum, Finset.mem_singleton, Finset.mem_image, Sum.exists,
        Finset.inl_mem_disjSum, Sum.map_inl, Sum.map_inr, Finset.inr_mem_disjSum]
      constructor
      · rintro rfl; exact Or.inr ⟨(), trivial, rfl⟩
      · rintro (⟨w, _, h⟩ | ⟨_, _, h⟩)
        · exact absurd h (by simp)
        · exact (Sum.inr.inj h).symm
  have h2 : Set.InjOn (Sum.map id fun _ : Unit => i)
      (((cls Y c (i + 1)).disjSum {()} : Finset (V ⊕ Unit)) : Set (V ⊕ Unit)) := by
    rintro (v | v) _ (w | w) _ h
    · simpa using h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
  rw [h1, per_image _ _ _ h2]
  unfold qrow bl
  rw [List.map_map, List.map_cons, List.map_map]
  refine per_cons_congr _ _ _ _ _ _ ?_ ?_
  · rintro (y | y) hy
    · rw [Finset.inl_mem_disjSum, mem_cls] at hy
      simp [rowOf, hy.2]
    · simp [rowOf]
  · rintro x hx (y | y) hy
    · rw [Finset.inl_mem_disjSum, mem_cls] at hy
      rw [Finset.mem_toList, mem_cls] at hx
      simp [rowOf, hy.2, hx.2]
    · rw [Finset.mem_toList, mem_cls] at hx
      simp [rowOf, hx.2]

lemma block_vanish (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) {i j : ZMod 4} (hij : i ≠ j)
    (ρ : V → R) (κ : R) :
    ∀ σ ∈ (qrow T Y c i ρ κ).map (rowOf c), ∀ z ∈ ccol Y c j, σ z = 0 := by
  intro σ hσ z hz
  rw [List.mem_map] at hσ
  obtain ⟨τ, hτ, rfl⟩ := hσ
  have h1 : τ.1 = i := by
    unfold qrow at hτ
    rw [List.mem_cons, List.mem_map] at hτ
    rcases hτ with rfl | ⟨x, hx, rfl⟩
    · rfl
    · rw [Finset.mem_toList, mem_cls] at hx
      exact hx.2
  unfold ccol at hz
  rcases z with z | z
  · rw [Finset.inl_mem_disjSum, mem_cls] at hz
    simp only [rowOf, Sum.elim_inl, h1, hz.2]
    rw [ite_eq_right]
    intro h; exact hij (add_right_cancel h).symm
  · rw [Finset.inr_mem_disjSum, Finset.mem_singleton] at hz
    simp only [rowOf, Sum.elim_inr, h1, hz]
    rw [ite_eq_right]
    exact fun h => hij h.symm

lemma ccol_disjoint (Y : Finset V) (c : V → ZMod 4) {i j : ZMod 4} (hij : i ≠ j) :
    Disjoint (ccol Y c i) (ccol Y c j) := by
  rw [Finset.disjoint_left]
  rintro (z | z) h1 h2
  · unfold ccol at h1 h2
    rw [Finset.inl_mem_disjSum, mem_cls] at h1 h2
    exact hij (add_right_cancel (h1.2.symm.trans h2.2))
  · unfold ccol at h1 h2
    rw [Finset.inr_mem_disjSum, Finset.mem_singleton] at h1 h2
    exact hij (h1.symm.trans h2)

lemma zmod4_cases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

lemma toList_split (Y : Finset V) (c : V → ZMod 4) :
    Y.toList.Perm ((cls Y c 0).toList ++ ((cls Y c 2).toList ++
      ((cls Y c 1).toList ++ (cls Y c 3).toList))) := by
  have hd : ∀ i j : ZMod 4, i ≠ j → ∀ v, v ∈ cls Y c i → v ∈ cls Y c j → False := by
    intro i j hij v h1 h2
    rw [mem_cls] at h1 h2
    exact hij (h1.2.symm.trans h2.2)
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)]
  · intro v
    simp only [List.mem_append, Finset.mem_toList, mem_cls]
    have h := zmod4_cases (c v)
    tauto
  · refine List.Nodup.append (Finset.nodup_toList _) (List.Nodup.append (Finset.nodup_toList _)
      (List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_) ?_) ?_
    · intro v h1 h2
      rw [Finset.mem_toList] at h1 h2
      exact hd 1 3 (by decide) v h1 h2
    · intro v h1 h2
      rw [List.mem_append, Finset.mem_toList, Finset.mem_toList] at h2
      rw [Finset.mem_toList] at h1
      rcases h2 with h2 | h2
      · exact hd 2 1 (by decide) v h1 h2
      · exact hd 2 3 (by decide) v h1 h2
    · intro v h1 h2
      rw [List.mem_append, List.mem_append, Finset.mem_toList, Finset.mem_toList,
        Finset.mem_toList] at h2
      rw [Finset.mem_toList] at h1
      rcases h2 with h2 | h2 | h2
      · exact hd 0 2 (by decide) v h1 h2
      · exact hd 0 1 (by decide) v h1 h2
      · exact hd 0 3 (by decide) v h1 h2

lemma list_shuffle {α : Type*} (a b c d : α) (p q r t : List α) :
    ([a, b, c, d] ++ (p ++ (q ++ (r ++ t)))).Perm
      ((a :: p) ++ ((b :: q) ++ ((c :: r) ++ (d :: t)))) := by
  rw [← Multiset.coe_eq_coe]
  have h : ∀ (x : α) (l : List α), ((x :: l : List α) : Multiset α) = {x} + (l : Multiset α) :=
    fun _ _ => rfl
  simp only [← Multiset.coe_add, h, Multiset.coe_nil, add_zero]
  abel

/-- The summand of `F` is a product of four blocks. -/
theorem summand_eq [Fintype V] (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (ρ σ : V → R)
    (κ μ : R) :
    per (([(0, ρ, κ), (2, ρ, κ), (1, σ, μ), (3, σ, μ)] ++ pts T Y c).map (rowOf c))
      (Y.disjSum univ) =
      bl T ρ κ (cls Y c 0) (cls Y c 1) * bl T ρ κ (cls Y c 2) (cls Y c 3) *
        bl T σ μ (cls Y c 1) (cls Y c 2) * bl T σ μ (cls Y c 3) (cls Y c 0) := by
  have h1 : ([(0, ρ, κ), (2, ρ, κ), (1, σ, μ), (3, σ, μ)] ++ pts T Y c).Perm
      (qrow T Y c 0 ρ κ ++ (qrow T Y c 2 ρ κ ++ (qrow T Y c 1 σ μ ++ qrow T Y c 3 σ μ))) := by
    unfold pts
    refine (((toList_split Y c).map _).append_left _).trans ?_
    simp only [List.map_append]
    exact list_shuffle _ _ _ _ _ _ _ _
  have h2 : Y.disjSum (univ : Finset (ZMod 4)) =
      ccol Y c 0 ∪ (ccol Y c 2 ∪ (ccol Y c 1 ∪ ccol Y c 3)) := by
    ext z
    rcases z with v | j
    · have e1 : (0 : ZMod 4) + 1 = 1 := by decide
      have e2 : (2 : ZMod 4) + 1 = 3 := by decide
      have e3 : (1 : ZMod 4) + 1 = 2 := by decide
      have e4 : (3 : ZMod 4) + 1 = 0 := by decide
      simp only [Finset.mem_union, ccol, Finset.inl_mem_disjSum, mem_cls, e1, e2, e3, e4]
      have h := zmod4_cases (c v)
      tauto
    · simp only [Finset.mem_union, ccol, Finset.inr_mem_disjSum, Finset.mem_singleton,
        Finset.mem_univ, true_iff]
      rcases zmod4_cases j with h | h | h | h <;> simp [h]
  rw [per_perm (h1.map _), h2]
  simp only [List.map_append]
  have hv := fun (i j : ZMod 4) (hij : i ≠ j) (ρ : V → R) (κ : R) => block_vanish T Y c hij ρ κ
  have hd := fun (i j : ZMod 4) (hij : i ≠ j) => ccol_disjoint Y c hij
  rw [per_append, per_append, per_append, block_eq, block_eq, block_eq, block_eq]
  · have e1 : (0 : ZMod 4) + 1 = 1 := by decide
    have e2 : (2 : ZMod 4) + 1 = 3 := by decide
    have e3 : (1 : ZMod 4) + 1 = 2 := by decide
    have e4 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [e1, e2, e3, e4]
    ring
  · exact hd 1 3 (by decide)
  · exact hv 1 3 (by decide) σ μ
  · exact hv 3 1 (by decide) σ μ
  · rw [Finset.disjoint_union_right]
    exact ⟨hd 2 1 (by decide), hd 2 3 (by decide)⟩
  · intro τ hτ y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact hv 2 1 (by decide) ρ κ τ hτ y hy
    · exact hv 2 3 (by decide) ρ κ τ hτ y hy
  · intro τ hτ y hy
    rw [List.mem_append] at hτ
    rcases hτ with hτ | hτ
    · exact hv 1 2 (by decide) σ μ τ hτ y hy
    · exact hv 3 2 (by decide) σ μ τ hτ y hy
  · rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hd 0 2 (by decide), hd 0 1 (by decide), hd 0 3 (by decide)⟩
  · intro τ hτ y hy
    rw [Finset.mem_union, Finset.mem_union] at hy
    rcases hy with hy | hy | hy
    · exact hv 0 2 (by decide) ρ κ τ hτ y hy
    · exact hv 0 1 (by decide) ρ κ τ hτ y hy
    · exact hv 0 3 (by decide) ρ κ τ hτ y hy
  · intro τ hτ y hy
    rw [List.mem_append, List.mem_append] at hτ
    rcases hτ with hτ | hτ | hτ
    · exact hv 2 0 (by decide) ρ κ τ hτ y hy
    · exact hv 1 0 (by decide) σ μ τ hτ y hy
    · exact hv 3 0 (by decide) σ μ τ hτ y hy

end Blocks

/-! ### Rotations and reflections of the four classes -/

section Symm

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma univ4 : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide

lemma sum_symm4 (Y : Finset V) (y₀ : V) (hy₀ : y₀ ∈ Y) (n : (V → ZMod 4) → ZMod 4)
    (h2 : ∀ c ∈ Cl Y, n (fun v => if v ∈ Y then c v + 2 else 0) = n c)
    (hneg : ∀ c ∈ Cl Y, red (n c) + red (n fun v => -c v) = 0)
    (hneg' : ∀ c ∈ Cl Y, red (n c) ≠ 0 → (fun v => -c v) ≠ c)
    (hr : ∀ c ∈ Cl Y, red (n c) + red (n fun v => if v ∈ Y then 2 - c v else 0) = 0)
    (hr' : ∀ c ∈ Cl Y, red (n c) ≠ 0 → (fun v => if v ∈ Y then 2 - c v else 0) ≠ c) :
    ∑ c ∈ Cl Y, n c = 0 := by
  have key : ∀ a : ZMod 4, ∑ c ∈ Cl Y with c y₀ = a + 2, n c = ∑ c ∈ Cl Y with c y₀ = a, n c := by
    intro a
    refine (Finset.sum_nbij' (fun c v => if v ∈ Y then c v + 2 else 0)
      (fun c v => if v ∈ Y then c v - 2 else 0) ?_ ?_ ?_ ?_ ?_).symm
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      exact ⟨fun v hv => ite_eq_right hv, by simp [hy₀, hc.2]⟩
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      exact ⟨fun v hv => ite_eq_right hv, by simp [hy₀, hc.2]⟩
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc
      funext v
      by_cases hv : v ∈ Y
      · simp [hv]
      · simp [hv, hc.1 v hv]
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc
      funext v
      by_cases hv : v ∈ Y
      · simp [hv]
      · simp [hv, hc.1 v hv]
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact (h2 c hc.1).symm
  have h0 : red (∑ c ∈ Cl Y with c y₀ = 0, n c) = 0 := by
    rw [map_sum]
    refine Finset.sum_involution (fun c _ => fun v => -c v) ?_ ?_ ?_ ?_
    · intro c hc; exact hneg c (Finset.mem_filter.1 hc).1
    · intro c hc h; exact hneg' c (Finset.mem_filter.1 hc).1 h
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [hc.1 v hv, neg_zero]
      · change -c y₀ = 0
        rw [hc.2, neg_zero]
    · intro c _; funext v; exact neg_neg _
  have h1 : red (∑ c ∈ Cl Y with c y₀ = 1, n c) = 0 := by
    rw [map_sum]
    refine Finset.sum_involution (fun c _ => fun v => if v ∈ Y then 2 - c v else 0) ?_ ?_ ?_ ?_
    · intro c hc; exact hr c (Finset.mem_filter.1 hc).1
    · intro c hc h; exact hr' c (Finset.mem_filter.1 hc).1 h
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc ⊢
      refine ⟨fun v hv => ite_eq_right hv, ?_⟩
      change (if y₀ ∈ Y then 2 - c y₀ else 0) = 1
      rw [ite_eq_left hy₀, hc.2]; decide
    · intro c hc
      rw [Finset.mem_filter, mem_Cl] at hc
      funext v
      by_cases hv : v ∈ Y
      · simp [hv]
      · simp [hv, hc.1 v hv]
  rw [← Finset.sum_fiberwise (Cl Y) (fun c => c y₀) n, univ4, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have k0 := key 0
  have k1 := key 1
  rw [show (0 : ZMod 4) + 2 = 2 by decide] at k0
  rw [show (1 : ZMod 4) + 2 = 3 by decide] at k1
  rw [k0, k1]
  have m0 := two_mul_eq (∑ c ∈ Cl Y with c y₀ = 0, n c) 0 (by rw [h0, map_zero])
  have m1 := two_mul_eq (∑ c ∈ Cl Y with c y₀ = 1, n c) 0 (by rw [h1, map_zero])
  linear_combination m0 + m1

end Symm

end TournamentParity
