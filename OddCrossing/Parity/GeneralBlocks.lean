import OddCrossing.Parity.Blocks
import OddCrossing.Parity.ThreePaths

/-! The blocks of the four classes with any beginnings and ends, and the role of a sink in a row or in a column. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section GenBlocks

variable {V : Type*} [DecidableEq V] {R : Type*} [CommSemiring R]

lemma per_append_congr {α ι₁ ι₂ : Type*} [DecidableEq α] (l₁ : List ι₁) (l₂ : List ι₂)
    (f₁ g₁ : ι₁ → α → R) (f₂ g₂ : ι₂ → α → R) (B : Finset α)
    (h₁ : ∀ i ∈ l₁, ∀ y ∈ B, f₁ i y = g₁ i y) (h₂ : ∀ i ∈ l₂, ∀ y ∈ B, f₂ i y = g₂ i y) :
    per (l₁.map f₁ ++ l₂.map f₂) B = per (l₁.map g₁ ++ l₂.map g₂) B := by
  have := per_map_congr (l₁.map Sum.inl ++ l₂.map Sum.inr) (Sum.elim f₁ f₂) (Sum.elim g₁ g₂) B (by
    intro i hi y hy
    rw [List.mem_append, List.mem_map, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact h₁ j hj y hy
    · exact h₂ j hj y hy)
  simpa [List.map_append, Function.comp_def] using this

/-- One block with a list `σ` of beginnings and with the ends `ε`. -/
noncomputable def blk (T : V → V → R) (σ : List ((V → R) × R)) (X X' : Finset V)
    (ε : Finset Unit) : R :=
  per ((σ.map fun τ => Sum.elim τ.1 fun _ : Unit => τ.2) ++
    X.toList.map fun x => Sum.elim (T x) fun _ : Unit => 1) (X'.disjSum ε)

noncomputable def qrowG (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4)
    (σ : List ((V → R) × R)) : List (ZMod 4 × (V → R) × R) :=
  (σ.map fun τ => (i, τ.1, τ.2)) ++ (cls Y c i).toList.map fun x => (c x, T x, 1)

def ccolG (Y : Finset V) (c : V → ZMod 4) (E : Finset (ZMod 4)) (i : ZMod 4) :
    Finset (V ⊕ ZMod 4) := (cls Y c (i + 1)).disjSum (E.filter fun j => j = i)

lemma block_eqG (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (E : Finset (ZMod 4)) (i : ZMod 4)
    (σ : List ((V → R) × R)) :
    per ((qrowG T Y c i σ).map (rowOf c)) (ccolG Y c E i) =
      blk T σ (cls Y c i) (cls Y c (i + 1)) (if i ∈ E then {()} else ∅) := by
  have h1 : ccolG Y c E i = ((cls Y c (i + 1)).disjSum (if i ∈ E then {()} else ∅)).image
      (Sum.map id fun _ : Unit => i) := by
    ext v
    rcases v with v | v
    · simp [ccolG]
    · simp only [ccolG, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_image, Sum.exists,
        Finset.inl_mem_disjSum, Sum.map_inl, Sum.map_inr]
      constructor
      · rintro ⟨h2, rfl⟩
        exact Or.inr ⟨(), by simp [h2], rfl⟩
      · rintro (⟨w, _, h⟩ | ⟨u, h2, h⟩)
        · exact absurd h (by simp)
        · have h3 := Sum.inr.inj h
          subst h3
          by_cases h4 : i ∈ E
          · exact ⟨h4, rfl⟩
          · rw [ite_eq_right h4] at h2
            exact absurd h2 (Finset.notMem_empty _)
  have h2 : Set.InjOn (Sum.map id fun _ : Unit => i)
      (((cls Y c (i + 1)).disjSum (if i ∈ E then {()} else ∅) : Finset (V ⊕ Unit)) :
        Set (V ⊕ Unit)) := by
    rintro (v | v) _ (w | w) _ h
    · simpa using h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
  rw [h1, per_image _ _ _ h2]
  unfold qrowG blk
  rw [List.map_map, List.map_append, List.map_map, List.map_map]
  refine per_append_congr _ _ _ _ _ _ _ ?_ ?_
  · rintro τ _ (y | y) hy
    · rw [Finset.inl_mem_disjSum, mem_cls] at hy
      simp [rowOf, hy.2]
    · simp [rowOf]
  · rintro x hx (y | y) hy
    · rw [Finset.inl_mem_disjSum, mem_cls] at hy
      rw [Finset.mem_toList, mem_cls] at hx
      simp [rowOf, hy.2, hx.2]
    · rw [Finset.mem_toList, mem_cls] at hx
      simp [rowOf, hx.2]

lemma block_vanishG (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (E : Finset (ZMod 4))
    {i j : ZMod 4} (hij : i ≠ j) (σ : List ((V → R) × R)) :
    ∀ τ ∈ (qrowG T Y c i σ).map (rowOf c), ∀ z ∈ ccolG Y c E j, τ z = 0 := by
  intro σ' hσ z hz
  rw [List.mem_map] at hσ
  obtain ⟨τ, hτ, rfl⟩ := hσ
  have h1 : τ.1 = i := by
    unfold qrowG at hτ
    rw [List.mem_append, List.mem_map, List.mem_map] at hτ
    rcases hτ with ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
    · rfl
    · rw [Finset.mem_toList, mem_cls] at hx
      exact hx.2
  unfold ccolG at hz
  rcases z with z | z
  · rw [Finset.inl_mem_disjSum, mem_cls] at hz
    simp only [rowOf, Sum.elim_inl, h1, hz.2]
    rw [ite_eq_right]
    intro h; exact hij (add_right_cancel h).symm
  · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hz
    simp only [rowOf, Sum.elim_inr, h1, hz.2]
    rw [ite_eq_right]
    exact fun h => hij h.symm

lemma ccolG_disjoint (Y : Finset V) (c : V → ZMod 4) (E : Finset (ZMod 4)) {i j : ZMod 4}
    (hij : i ≠ j) : Disjoint (ccolG Y c E i) (ccolG Y c E j) := by
  rw [Finset.disjoint_left]
  rintro (z | z) h1 h2
  · unfold ccolG at h1 h2
    rw [Finset.inl_mem_disjSum, mem_cls] at h1 h2
    exact hij (add_right_cancel (h1.2.symm.trans h2.2))
  · unfold ccolG at h1 h2
    rw [Finset.inr_mem_disjSum, Finset.mem_filter] at h1 h2
    exact hij (h1.2.symm.trans h2.2)

lemma list_shuffleG {α : Type*} (a b c d p q r t : List α) :
    ((a ++ (b ++ (c ++ d))) ++ (p ++ (q ++ (r ++ t)))).Perm
      ((a ++ p) ++ ((c ++ q) ++ ((b ++ r) ++ (d ++ t)))) := by
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- The summand of `F` is a product of four blocks, for any beginnings and ends. -/
theorem summand_gen (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) (E : Finset (ZMod 4))
    (σ₀ σ₁ σ₂ σ₃ : List ((V → R) × R)) :
    per ((((σ₀.map fun τ => ((0 : ZMod 4), τ.1, τ.2)) ++ ((σ₁.map fun τ => ((1 : ZMod 4), τ.1, τ.2)) ++
      ((σ₂.map fun τ => ((2 : ZMod 4), τ.1, τ.2)) ++ (σ₃.map fun τ => ((3 : ZMod 4), τ.1, τ.2))))) ++
        pts T Y c).map (rowOf c)) (Y.disjSum E) =
      blk T σ₀ (cls Y c 0) (cls Y c 1) (if (0 : ZMod 4) ∈ E then {()} else ∅) *
      blk T σ₁ (cls Y c 1) (cls Y c 2) (if (1 : ZMod 4) ∈ E then {()} else ∅) *
      blk T σ₂ (cls Y c 2) (cls Y c 3) (if (2 : ZMod 4) ∈ E then {()} else ∅) *
      blk T σ₃ (cls Y c 3) (cls Y c 0) (if (3 : ZMod 4) ∈ E then {()} else ∅) := by
  have h1 : (((σ₀.map fun τ => ((0 : ZMod 4), τ.1, τ.2)) ++
      ((σ₁.map fun τ => ((1 : ZMod 4), τ.1, τ.2)) ++
      ((σ₂.map fun τ => ((2 : ZMod 4), τ.1, τ.2)) ++ (σ₃.map fun τ => ((3 : ZMod 4), τ.1, τ.2))))) ++
        pts T Y c).Perm
      (qrowG T Y c 0 σ₀ ++ (qrowG T Y c 2 σ₂ ++ (qrowG T Y c 1 σ₁ ++ qrowG T Y c 3 σ₃))) := by
    unfold pts
    refine (((toList_split Y c).map _).append_left _).trans ?_
    simp only [List.map_append]
    exact list_shuffleG _ _ _ _ _ _ _ _
  have h2 : Y.disjSum E =
      ccolG Y c E 0 ∪ (ccolG Y c E 2 ∪ (ccolG Y c E 1 ∪ ccolG Y c E 3)) := by
    ext z
    rcases z with v | j
    · have e1 : (0 : ZMod 4) + 1 = 1 := by decide
      have e2 : (2 : ZMod 4) + 1 = 3 := by decide
      have e3 : (1 : ZMod 4) + 1 = 2 := by decide
      have e4 : (3 : ZMod 4) + 1 = 0 := by decide
      simp only [Finset.mem_union, ccolG, Finset.inl_mem_disjSum, mem_cls, e1, e2, e3, e4]
      have h := zmod4_cases (c v)
      tauto
    · simp only [Finset.mem_union, ccolG, Finset.inr_mem_disjSum, Finset.mem_filter]
      have h := zmod4_cases j
      tauto
  rw [per_perm (h1.map _), h2]
  simp only [List.map_append]
  have hv := fun (i j : ZMod 4) (hij : i ≠ j) (σ : List ((V → R) × R)) =>
    block_vanishG T Y c E hij σ
  have hd := fun (i j : ZMod 4) (hij : i ≠ j) => ccolG_disjoint Y c E hij
  rw [per_append, per_append, per_append, block_eqG, block_eqG, block_eqG, block_eqG]
  · have e1 : (0 : ZMod 4) + 1 = 1 := by decide
    have e2 : (2 : ZMod 4) + 1 = 3 := by decide
    have e3 : (1 : ZMod 4) + 1 = 2 := by decide
    have e4 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [e1, e2, e3, e4]
    ring
  · exact hd 1 3 (by decide)
  · exact hv 1 3 (by decide) σ₁
  · exact hv 3 1 (by decide) σ₃
  · rw [Finset.disjoint_union_right]
    exact ⟨hd 2 1 (by decide), hd 2 3 (by decide)⟩
  · intro τ hτ y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact hv 2 1 (by decide) σ₂ τ hτ y hy
    · exact hv 2 3 (by decide) σ₂ τ hτ y hy
  · intro τ hτ y hy
    rw [List.mem_append] at hτ
    rcases hτ with hτ | hτ
    · exact hv 1 2 (by decide) σ₁ τ hτ y hy
    · exact hv 3 2 (by decide) σ₃ τ hτ y hy
  · rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hd 0 2 (by decide), hd 0 1 (by decide), hd 0 3 (by decide)⟩
  · intro τ hτ y hy
    rw [Finset.mem_union, Finset.mem_union] at hy
    rcases hy with hy | hy | hy
    · exact hv 0 2 (by decide) σ₀ τ hτ y hy
    · exact hv 0 1 (by decide) σ₀ τ hτ y hy
    · exact hv 0 3 (by decide) σ₀ τ hτ y hy
  · intro τ hτ y hy
    rw [List.mem_append, List.mem_append] at hτ
    rcases hτ with hτ | hτ | hτ
    · exact hv 2 0 (by decide) σ₂ τ hτ y hy
    · exact hv 1 0 (by decide) σ₁ τ hτ y hy
    · exact hv 3 0 (by decide) σ₃ τ hτ y hy

end GenBlocks

/-! ### Sinks in rows and columns -/

section Sinks

variable {V : Type*} [DecidableEq V]

lemma blk_border (M : V → V → ZMod 2) (X X' : Finset V) :
    blk M [(fun _ => 1, 0)] X X' {()} = bv M X X' := per_border M X X'

/-- A sink in the rows uses the additional column. -/
lemma blk_row_sink (M : V → V → ZMod 2) {z : V} {X X' : Finset V} (hz : z ∉ X)
    (hM : ∀ y ∈ X', M z y = 0) :
    blk M [(fun _ => 1, 0)] X X' ∅ = bv M (insert z X) X' := by
  rw [← per_border]
  have h1 : (((Sum.elim (fun _ => 1) fun _ : Unit => 0) ::
      (insert z X).toList.map fun x => Sum.elim (M x) fun _ : Unit => 1) :
        List (V ⊕ Unit → ZMod 2)).Perm
      ((Sum.elim (M z) fun _ : Unit => 1) :: ((Sum.elim (fun _ => 1) fun _ : Unit => 0) ::
        X.toList.map fun x => Sum.elim (M x) fun _ : Unit => 1)) := by
    refine (((Finset.toList_insert hz).map _).cons _).trans ?_
    rw [List.map_cons]
    exact List.Perm.swap _ _ _
  rw [per_perm h1, per_cons, Finset.sum_disjSum, Finset.sum_singleton]
  rw [Finset.sum_eq_zero, zero_add]
  · simp only [Sum.elim_inr, one_mul, erase_inr', Finset.erase_singleton]
    rfl
  · intro y hy
    simp only [Sum.elim_inl, hM y hy, zero_mul]

/-- A sink in the columns is an additional column. -/
lemma per_rename (l : List V) (f : V → V → ZMod 2) (g : V → ZMod 2) {z : V} {Y : Finset V}
    (hz : z ∉ Y) (hg : ∀ x ∈ l, f x z = g x) :
    per (l.map fun x => Sum.elim (f x) fun _ : Unit => g x) (Y.disjSum {()}) =
      per (l.map f) (insert z Y) := by
  have h1 : (insert z Y) = (Y.disjSum {()}).image (Sum.elim id fun _ : Unit => z) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Sum.exists, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, Finset.mem_singleton, Sum.elim_inl, Sum.elim_inr, id]
    constructor
    · rintro (rfl | h)
      · exact Or.inr ⟨(), trivial, rfl⟩
      · exact Or.inl ⟨v, h, rfl⟩
    · rintro (⟨w, h, rfl⟩ | ⟨_, _, rfl⟩)
      · exact Or.inr h
      · exact Or.inl rfl
  have h2 : Set.InjOn (Sum.elim id fun _ : Unit => z) (Y.disjSum {()} : Finset (V ⊕ Unit)) := by
    rintro (v | v) hv (w | w) hw h
    · simpa using h
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at hv
      simp only [Sum.elim_inl, Sum.elim_inr, id] at h
      exact absurd (h ▸ hv) hz
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at hw
      simp only [Sum.elim_inl, Sum.elim_inr, id] at h
      exact absurd (h ▸ hw) hz
    · rfl
  rw [h1, per_image _ _ _ h2, List.map_map]
  refine per_map_congr l _ _ _ fun x hx y _ => ?_
  rcases y with y | y
  · rfl
  · simp only [Function.comp, Sum.elim_inr]
    exact (hg x hx).symm

lemma blk_col_sink (M : V → V → ZMod 2) {z : V} {X X' : Finset V} (hz : z ∉ X')
    (hM : ∀ x ∈ X, M x z = 1) :
    blk M [] X X' {()} = bv M X (insert z X') := by
  unfold bv blk
  rw [per_zero_of_col (l := X.toList.map fun x y => M x y + 1) (Finset.mem_insert_self z X'),
    add_zero, List.map_nil, List.nil_append,
    per_rename X.toList M (fun _ => 1) hz (fun x hx => hM x (Finset.mem_toList.1 hx))]
  intro ρ hρ
  rw [List.mem_map] at hρ
  obtain ⟨x, hx, rfl⟩ := hρ
  rw [Finset.mem_toList] at hx
  simp only [hM x hx]
  decide

/-- Both at the same time: `z` is a row, and `p` is a column. -/
lemma blk_both (M : V → V → ZMod 2) {z p : V} {X X' : Finset V} (hz : z ∉ X) (hp : p ∉ X')
    (hM : ∀ y ∈ insert p X', M z y = 0) (hMp : ∀ x ∈ X, M x p = 1) :
    blk M [(fun _ => 1, 1)] X X' {()} = bv M (insert z X) (insert p X') := by
  rw [← blk_row_sink M hz hM]
  unfold blk
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have h1 : ((insert p X').disjSum ∅ : Finset (V ⊕ Unit)) =
      (X'.disjSum {()}).image (Sum.elim Sum.inl fun _ : Unit => Sum.inl p) := by
    ext v
    rcases v with v | v
    · simp only [Finset.inl_mem_disjSum, Finset.mem_insert, Finset.mem_image, Sum.exists,
        Finset.inr_mem_disjSum, Finset.mem_singleton, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨(), trivial, rfl⟩
        · exact Or.inl ⟨v, h, rfl⟩
      · rintro (⟨w, h, h2⟩ | ⟨_, _, h2⟩)
        · exact Or.inr (Sum.inl.inj h2 ▸ h)
        · exact Or.inl (Sum.inl.inj h2).symm
    · simp only [Finset.inr_mem_disjSum, Finset.mem_image, Sum.exists, Sum.elim_inl, Sum.elim_inr]
      constructor
      · intro h; exact absurd h (Finset.notMem_empty _)
      · rintro (⟨w, _, h2⟩ | ⟨_, _, h2⟩)
        · exact absurd h2 (by simp)
        · exact absurd h2 (by simp)
  have h2 : Set.InjOn (Sum.elim Sum.inl fun _ : Unit => Sum.inl p : V ⊕ Unit → V ⊕ Unit)
      (X'.disjSum {()} : Finset (V ⊕ Unit)) := by
    rintro (v | v) hv (w | w) hw h
    · simpa using h
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at hv
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (Sum.inl.inj h ▸ hv) hp
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at hw
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (Sum.inl.inj h ▸ hw) hp
    · rfl
  rw [h1, per_image _ _ _ h2, List.map_cons, List.map_map]
  refine per_cons_congr _ _ _ _ _ _ ?_ ?_
  · rintro (y | y) _ <;> rfl
  · rintro x hx (y | y) _
    · rfl
    · simp only [Function.comp, Sum.elim_inr, Sum.elim_inl]
      exact (hMp x (Finset.mem_toList.1 hx)).symm

/-- Two sinks in the same class. -/
lemma bv_two_sinks (M : V → V → ZMod 2) {z p : V} (hzp : z ≠ p) {X X' : Finset V} (hz : z ∈ X')
    (hp : p ∈ X') (hMz : ∀ x ∈ X, M x z = 1) (hMp : ∀ x ∈ X, M x p = 1) : bv M X X' = 0 := by
  unfold bv
  rw [per_zero_of_col (l := X.toList.map fun x y => M x y + 1) hz, add_zero, per_transpose]
  · have h1 : X'.toList.Perm (z :: p :: ((X'.erase z).erase p).toList) := by
      have h2 : p ∈ X'.erase z := Finset.mem_erase.2 ⟨fun h => hzp h.symm, hp⟩
      have h3 : (X'.erase z).toList.Perm (p :: ((X'.erase z).erase p).toList) := by
        conv_lhs => rw [← Finset.insert_erase h2]
        exact Finset.toList_insert (Finset.notMem_erase p _)
      have h4 : X'.toList.Perm (z :: (X'.erase z).toList) := by
        conv_lhs => rw [← Finset.insert_erase hz]
        exact Finset.toList_insert (Finset.notMem_erase z X')
      exact h4.trans (h3.cons z)
    rw [per_perm (h1.map _), List.map_cons, List.map_cons, per_cons]
    simp only [per_cons]
    have h2 : ∑ y ∈ X, M y z * ∑ w ∈ X.erase y, M w p *
        per (((X'.erase z).erase p).toList.map fun y x => M x y) ((X.erase y).erase w) =
        ∑ y ∈ X, ∑ w ∈ X.erase y,
          per (((X'.erase z).erase p).toList.map fun y x => M x y) ((X.erase y).erase w) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hMz y hy, one_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hMp w (Finset.mem_of_mem_erase hw), one_mul]
    rw [h2]
    exact sum_per_zero _ _
  · intro ρ hρ
    rw [List.mem_map] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    rw [Finset.mem_toList] at hx
    simp only [hMz x hx]
    decide

/-- Two vertices with the same row. -/
lemma bv_twin (M : V → V → ZMod 2) {z p : V} {X X' : Finset V} (hz : z ∉ X) (hp : p ∉ X)
    (hM : ∀ y ∈ X', M z y = M p y) : bv M (insert z X) X' = bv M (insert p X) X' := by
  unfold bv
  rw [per_perm ((Finset.toList_insert hz).map _), per_perm ((Finset.toList_insert hz).map _),
    per_perm ((Finset.toList_insert hp).map _), per_perm ((Finset.toList_insert hp).map _),
    List.map_cons, List.map_cons, List.map_cons, List.map_cons]
  congr 1
  · exact per_cons_congr _ _ _ _ _ _ hM (fun _ _ _ _ => rfl)
  · exact per_cons_congr _ _ _ _ _ _ (fun y hy => by rw [hM y hy]) (fun _ _ _ _ => rfl)

/-- The value is symmetric if `M` is a tournament between `X` and `X'`. -/
lemma bv_comm (M : V → V → ZMod 2) {X X' : Finset V}
    (hM : ∀ x ∈ X, ∀ y ∈ X', M x y + M y x = 1) : bv M X X' = bv M X' X := by
  rw [bv_transpose]
  unfold bv
  rw [add_comm]
  congr 1
  · refine per_map_congr _ _ _ _ fun y hy x hx => ?_
    rw [Finset.mem_toList] at hy
    have h1 := hM x hx y hy
    have h2 := CharTwo.add_self_eq_zero (M x y)
    linear_combination -h1 + h2 
  · refine per_map_congr _ _ _ _ fun y hy x hx => ?_
    rw [Finset.mem_toList] at hy
    have h1 := hM x hx y hy
    have h2 := CharTwo.add_self_eq_zero (M y x)
    linear_combination h1 - h2

lemma bv_congr (M M' : V → V → ZMod 2) {X X' : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ X', M x y = M' x y) : bv M X X' = bv M' X X' := by
  unfold bv
  congr 1
  · exact per_map_congr _ _ _ _ fun x hx y hy => h x (Finset.mem_toList.1 hx) y hy
  · exact per_map_congr _ _ _ _ fun x hx y hy => by rw [h x (Finset.mem_toList.1 hx) y hy]

lemma card_eq_of_bv {M : V → V → ZMod 2} {X X' : Finset V} (h : bv M X X' ≠ 0) : #X = #X' := by
  by_contra hne
  apply h
  have h1 : ∀ f : V → V → ZMod 2, eqSum f X X' = 0 := by
    intro f
    unfold eqSum
    have : IsEmpty ({v // v ∈ X} ≃ {v // v ∈ X'}) := ⟨fun φ => hne (by
      simpa using Fintype.card_congr φ)⟩
    simp
  unfold bv
  rw [per_eq_eqSum, per_eq_eqSum (fun x y => M x y + 1), h1, h1, add_zero]

/-- The permanent is additive in every column. -/
lemma per_col_add {α ι : Type*} [DecidableEq α] (l : List ι) (f g h : ι → α → ZMod 2) {q : α}
    {B : Finset α} (hq : q ∈ B) (hf : ∀ i ∈ l, ∀ y ∈ B, y ≠ q → f i y = h i y)
    (hg : ∀ i ∈ l, ∀ y ∈ B, y ≠ q → g i y = h i y) (hs : ∀ i ∈ l, h i q = f i q + g i q) :
    per (l.map h) B = per (l.map f) B + per (l.map g) B := by
  induction l generalizing B with
  | nil => simp [Finset.ne_empty_of_mem hq]
  | cons i l ih =>
    simp only [List.map_cons, per_cons, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hyq : y = q
    · subst hyq
      have h1 : per (l.map f) (B.erase y) = per (l.map h) (B.erase y) :=
        per_map_congr _ _ _ _ fun j hj w hw => hf j (by simp [hj]) w (Finset.mem_of_mem_erase hw)
          (Finset.ne_of_mem_erase hw)
      have h2 : per (l.map g) (B.erase y) = per (l.map h) (B.erase y) :=
        per_map_congr _ _ _ _ fun j hj w hw => hg j (by simp [hj]) w (Finset.mem_of_mem_erase hw)
          (Finset.ne_of_mem_erase hw)
      rw [h1, h2, hs i (by simp)]; ring
    · rw [ih (Finset.mem_erase.2 ⟨fun h => hyq h.symm, hq⟩)
        (fun j hj w hw => hf j (by simp [hj]) w (Finset.mem_of_mem_erase hw))
        (fun j hj w hw => hg j (by simp [hj]) w (Finset.mem_of_mem_erase hw))
        (fun j hj => hs j (by simp [hj])), hf i (by simp) y hy hyq, hg i (by simp) y hy hyq]
      ring

end Sinks

end TournamentParity
