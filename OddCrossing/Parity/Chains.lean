import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Permanents, directed paths, and the expansion along chains. The vertices of a finite set `Y` are divided into four classes with the numbers
modulo four, and there are some additional rows (beginnings) and additional columns (ends) in the classes. The sum over all divisions of the
product of the four permanents between a class and the next one can be expanded along the rows: a beginning is continued by a directed path
through a set `B` of vertices, and the path ends in the class that is `#B` steps further. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

/-! ### Permanents, as a recursion over a list of rows -/

section Per

variable {α : Type*} [DecidableEq α] {R : Type*} [CommSemiring R]

/-- The permanent of a list of rows over a finite set of columns, expanded along the first row. -/
def per : List (α → R) → Finset α → R
  | [], B => if B = ∅ then 1 else 0
  | ρ :: l, B => ∑ y ∈ B, ρ y * per l (B.erase y)

@[simp] lemma per_nil (B : Finset α) : per ([] : List (α → R)) B = if B = ∅ then 1 else 0 := rfl

lemma per_cons (ρ : α → R) (l : List (α → R)) (B : Finset α) :
    per (ρ :: l) B = ∑ y ∈ B, ρ y * per l (B.erase y) := rfl

lemma sum_erase_comm {M : Type*} [AddCommMonoid M] (B : Finset α) (f : α → α → M) :
    ∑ y ∈ B, ∑ z ∈ B.erase y, f y z = ∑ z ∈ B, ∑ y ∈ B.erase z, f y z := by
  refine Finset.sum_comm' ?_
  intro y z
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h1 h.symm, h3⟩

lemma per_perm {l₁ l₂ : List (α → R)} (h : l₁.Perm l₂) : ∀ B, per l₁ B = per l₂ B := by
  induction h with
  | nil => intro B; rfl
  | cons ρ _ ih => intro B; simp only [per_cons, ih]
  | swap ρ σ l =>
    intro B
    simp only [per_cons, Finset.mul_sum]
    rw [sum_erase_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.erase_right_comm]; ring
  | trans _ _ ih₁ ih₂ => intro B; rw [ih₁, ih₂]

lemma per_map_congr {ι : Type*} (l : List ι) (f g : ι → α → R) (B : Finset α)
    (h : ∀ i ∈ l, ∀ y ∈ B, f i y = g i y) : per (l.map f) B = per (l.map g) B := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, per_cons]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [h i (by simp) y hy,
      ih _ (fun j hj z hz => h j (by simp [hj]) z (Finset.mem_of_mem_erase hz))]

lemma map_per {S : Type*} [CommSemiring S] (φ : R →+* S) (l : List (α → R)) (B : Finset α) :
    φ (per l B) = per (l.map fun ρ y => φ (ρ y)) B := by
  induction l generalizing B with
  | nil => simp only [per_nil, List.map_nil]; split_ifs <;> simp
  | cons ρ l ih => simp only [List.map_cons, per_cons, map_sum, map_mul, ih]

/-- A column of zeros. -/
lemma per_zero_of_col {l : List (α → R)} {B : Finset α} {a : α} (ha : a ∈ B)
    (h : ∀ ρ ∈ l, ρ a = 0) : per l B = 0 := by
  induction l generalizing B with
  | nil => rw [per_nil, ite_eq_right (Finset.ne_empty_of_mem ha)]
  | cons ρ l ih =>
    rw [per_cons]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = a
    · rw [hy, h ρ (by simp), zero_mul]
    · rw [ih (Finset.mem_erase.2 ⟨fun h' => hy h'.symm, ha⟩) (fun σ hσ => h σ (by simp [hσ])),
        mul_zero]

/-- A matrix with two blocks. -/
lemma per_append (l₁ l₂ : List (α → R)) (B₁ B₂ : Finset α) (hd : Disjoint B₁ B₂)
    (h₁ : ∀ ρ ∈ l₁, ∀ y ∈ B₂, ρ y = 0) (h₂ : ∀ ρ ∈ l₂, ∀ y ∈ B₁, ρ y = 0) :
    per (l₁ ++ l₂) (B₁ ∪ B₂) = per l₁ B₁ * per l₂ B₂ := by
  induction l₁ generalizing B₁ with
  | nil =>
    simp only [List.nil_append, per_nil]
    split_ifs with h
    · subst h; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h
      rw [zero_mul, per_zero_of_col (Finset.mem_union_left _ ha) (fun ρ hρ => h₂ ρ hρ a ha)]
  | cons ρ l₁ ih =>
    simp only [List.cons_append, per_cons]
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := B₂), add_zero, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy2 : y ∉ B₂ := Finset.disjoint_left.1 hd hy
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hy2,
        ih (B₁.erase y) (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd)
          (fun σ hσ => h₁ σ (by simp [hσ]))
          (fun σ hσ z hz => h₂ σ hσ z (Finset.mem_of_mem_erase hz)), mul_assoc]
    · intro y hy
      rw [h₁ ρ (by simp) y hy, zero_mul]

end Per

/-! ### Directed paths, as a recursion -/

section Path

variable {V : Type*} [DecidableEq V] {R : Type*} [CommSemiring R]

/-- The sum over all paths through exactly the vertices of `B` (with `n = #B` vertices). The first step has the weight `ρ`, and the empty
path has the weight `κ`. -/
def pw (T : V → V → R) : ℕ → (V → R) → R → Finset V → R
  | 0, _, κ, B => if B = ∅ then κ else 0
  | n + 1, ρ, _, B => ∑ y ∈ B, ρ y * pw T n (T y) 1 (B.erase y)

/-- The sum over all paths through exactly the vertices of `B`. -/
def path (T : V → V → R) (ρ : V → R) (κ : R) (B : Finset V) : R := pw T (#B) ρ κ B

@[simp] lemma path_empty (T : V → V → R) (ρ : V → R) (κ : R) : path T ρ κ ∅ = κ := by
  simp [path, pw]

lemma path_eq (T : V → V → R) (ρ : V → R) (κ : R) (B : Finset V) :
    path T ρ κ B = (if B = ∅ then κ else 0) + ∑ y ∈ B, ρ y * path T (T y) 1 (B.erase y) := by
  rcases Finset.eq_empty_or_nonempty B with rfl | hB
  · simp
  · rw [ite_eq_right hB.ne_empty, zero_add]
    obtain ⟨n, hn⟩ : ∃ n, #B = n + 1 := ⟨#B - 1, by have := hB.card_pos; omega⟩
    unfold path
    rw [hn]
    simp only [pw]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.card_erase_of_mem hy, hn, Nat.add_sub_cancel]

/-- The pairs `(y, B)` with `y ∈ B ⊆ Y` are the pairs `(y, B')` with `B' ⊆ Y \ {y}`. -/
lemma sum_powerset_mem {M : Type*} [AddCommMonoid M] (Y : Finset V) (g : V → Finset V → M) :
    ∑ B ∈ Y.powerset, ∑ y ∈ B, g y (B.erase y) = ∑ y ∈ Y, ∑ B ∈ (Y.erase y).powerset, g y B := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun p => ⟨insert p.1 p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, y⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.1 h.2, Finset.erase_subset_erase _ h.1⟩
  · rintro ⟨y, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.insert_subset h.1 (h.2.trans (Finset.erase_subset _ _)),
      Finset.mem_insert_self _ _⟩
  · rintro ⟨B, y⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    simp only [Finset.insert_erase h.2]
  · rintro ⟨y, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    have hy : y ∉ B := fun hh => Finset.notMem_erase y Y (h.2 hh)
    simp only [Finset.erase_insert hy]
  · rintro ⟨B, y⟩ _
    rfl

end Path

/-! ### Four classes: the expansion along the rows -/

section Classes

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommSemiring R]

/-- The divisions of `Y` into four classes, as functions that are `0` outside of `Y`. -/
def Cl (Y : Finset V) : Finset (V → ZMod 4) :=
  Fintype.piFinset fun v => if v ∈ Y then univ else {0}

lemma mem_Cl {Y : Finset V} {c : V → ZMod 4} : c ∈ Cl Y ↔ ∀ v, v ∉ Y → c v = 0 := by
  unfold Cl
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun v => ?_
  by_cases h : v ∈ Y <;> simp [h]

lemma sum_Cl_split {Y : Finset V} {y : V} (hy : y ∈ Y) (b : ZMod 4) (G : (V → ZMod 4) → R) :
    ∑ c ∈ Cl Y, (if c y = b then G c else 0) =
      ∑ c ∈ Cl (Y.erase y), G (Function.update c y b) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => Function.update c y 0) (fun c => Function.update c y b)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, mem_Cl] at hc
    rw [mem_Cl]
    intro v hv
    by_cases h : v = y
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hc.1 v fun h' => hv (Finset.mem_erase.2 ⟨h, h'⟩)
  · intro c hc
    rw [mem_Cl] at hc
    rw [Finset.mem_filter, mem_Cl]
    refine ⟨fun v hv => ?_, by simp⟩
    have h : v ≠ y := fun h => hv (h ▸ hy)
    rw [Function.update_of_ne h]
    exact hc v fun h' => hv (Finset.mem_of_mem_erase h')
  · intro c hc
    rw [Finset.mem_filter] at hc
    simp only [Function.update_idem]
    rw [← hc.2, Function.update_eq_self]
  · intro c hc
    rw [mem_Cl] at hc
    simp only [Function.update_idem]
    have := hc y (Finset.notMem_erase y Y)
    rw [← this, Function.update_eq_self]
  · intro c hc
    rw [Finset.mem_filter] at hc
    simp only [Function.update_idem]
    rw [← hc.2, Function.update_eq_self]

/-- The row of a beginning in the class `τ.1`: the vertices of the next class have the weight `τ.2.1`, and the end of the same class has the
weight `τ.2.2`. -/
def rowOf (c : V → ZMod 4) (τ : ZMod 4 × (V → R) × R) : V ⊕ ZMod 4 → R :=
  Sum.elim (fun y => if c y = τ.1 + 1 then τ.2.1 y else 0) (fun j => if j = τ.1 then τ.2.2 else 0)

/-- The vertices of `Y` as rows. -/
noncomputable def pts (T : V → V → R) (Y : Finset V) (c : V → ZMod 4) :
    List (ZMod 4 × (V → R) × R) := Y.toList.map fun x => (c x, T x, 1)

/-- The sum over all divisions into four classes. The list `l` contains the beginnings, and `E` contains the classes of the ends. -/
noncomputable def F (T : V → V → R) (Y : Finset V) (l : List (ZMod 4 × (V → R) × R))
    (E : Finset (ZMod 4)) : R :=
  ∑ c ∈ Cl Y, per ((l ++ pts T Y c).map (rowOf c)) (Y.disjSum E)

lemma erase_inl (Y : Finset V) (E : Finset (ZMod 4)) (y : V) :
    (Y.disjSum E).erase (Sum.inl y) = (Y.erase y).disjSum E := by
  ext (v | j) <;> simp

lemma erase_inr (Y : Finset V) (E : Finset (ZMod 4)) (j : ZMod 4) :
    (Y.disjSum E).erase (Sum.inr j) = Y.disjSum (E.erase j) := by
  ext (v | j) <;> simp

lemma F_cons (T : V → V → R) (Y : Finset V) (a : ZMod 4) (ρ : V → R) (κ : R)
    (l : List (ZMod 4 × (V → R) × R)) (E : Finset (ZMod 4)) :
    F T Y ((a, ρ, κ) :: l) E = (if a ∈ E then κ * F T Y l (E.erase a) else 0) +
      ∑ y ∈ Y, ρ y * F T (Y.erase y) ((a + 1, T y, 1) :: l) E := by
  unfold F
  simp only [List.cons_append, List.map_cons, per_cons (rowOf _ (a, ρ, κ)), Finset.sum_disjSum,
    Finset.sum_add_distrib, erase_inl, erase_inr]
  rw [add_comm]
  congr 1
  · simp only [rowOf, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mul_sum]
    have h1 : ∀ c : V → ZMod 4, rowOf c (a, ρ, κ) (Sum.inl y) *
        per ((l ++ pts T Y c).map (rowOf c)) ((Y.erase y).disjSum E) =
        if c y = a + 1 then ρ y * per ((l ++ pts T Y c).map (rowOf c)) ((Y.erase y).disjSum E)
          else 0 := by
      intro c
      simp only [rowOf, Sum.elim_inl, ite_mul, zero_mul]
    simp only [h1]
    rw [sum_Cl_split hy]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have h2 : (l ++ pts T Y (Function.update c y (a + 1))).Perm
        ((a + 1, T y, 1) :: (l ++ pts T (Y.erase y) c)) := by
      have h3 : (pts T Y (Function.update c y (a + 1))).Perm
          ((a + 1, T y, 1) :: pts T (Y.erase y) c) := by
        unfold pts
        have h4 : (Y.toList).Perm (y :: (Y.erase y).toList) := by
          conv_lhs => rw [← Finset.insert_erase hy]
          exact Finset.toList_insert (Finset.notMem_erase y Y)
        refine (h4.map _).trans ?_
        rw [List.map_cons, Function.update_self]
        refine List.Perm.cons _ (List.Perm.of_eq ?_)
        refine List.map_congr_left fun x hx => ?_
        rw [Finset.mem_toList] at hx
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      exact (h3.append_left l).trans List.perm_middle
    rw [per_perm (h2.map _), ← List.map_cons, ← List.cons_append]
    refine per_map_congr _ _ _ _ fun τ _ z hz => ?_
    rcases z with z | j
    · have hz' : z ≠ y := by
        rw [Finset.inl_mem_disjSum] at hz
        exact Finset.ne_of_mem_erase hz
      simp only [rowOf, Sum.elim_inl, Function.update_of_ne hz']
    · rfl

/-- **The expansion along a beginning** in the class `a`: it runs through a set `B` and ends in the class `a + #B`. -/
theorem F_path (T : V → V → R) (l : List (ZMod 4 × (V → R) × R)) (E : Finset (ZMod 4)) :
    ∀ (n : ℕ) (Y : Finset V), #Y = n → ∀ (a : ZMod 4) (ρ : V → R) (κ : R),
    F T Y ((a, ρ, κ) :: l) E = ∑ B ∈ Y.powerset, path T ρ κ B *
      (if a + (#B : ZMod 4) ∈ E then F T (Y \ B) l (E.erase (a + (#B : ZMod 4))) else 0) := by
  intro n
  induction n with
  | zero =>
    intro Y hY a ρ κ
    rw [Finset.card_eq_zero] at hY
    subst hY
    rw [F_cons]
    simp
  | succ n ih =>
    intro Y hY a ρ κ
    rw [F_cons]
    have h1 : ∀ y ∈ Y, ρ y * F T (Y.erase y) ((a + 1, T y, 1) :: l) E =
        ∑ B ∈ (Y.erase y).powerset, ρ y * path T (T y) 1 B *
          (if a + ((#B : ZMod 4) + 1) ∈ E then
            F T ((Y.erase y) \ B) l (E.erase (a + ((#B : ZMod 4) + 1))) else 0) := by
      intro y hy
      rw [ih (Y.erase y) (by rw [Finset.card_erase_of_mem hy, hY, Nat.add_sub_cancel]) (a + 1) (T y) 1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [show a + 1 + (#B : ZMod 4) = a + ((#B : ZMod 4) + 1) by ring, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← sum_powerset_mem Y (fun y B => ρ y * path T (T y) 1 B *
          (if a + ((#B : ZMod 4) + 1) ∈ E then
            F T ((Y.erase y) \ B) l (E.erase (a + ((#B : ZMod 4) + 1))) else 0))]
    have h2 : ∀ B ∈ Y.powerset, path T ρ κ B *
        (if a + (#B : ZMod 4) ∈ E then F T (Y \ B) l (E.erase (a + (#B : ZMod 4))) else 0) =
        (if B = ∅ then κ * (if a + (#B : ZMod 4) ∈ E then
          F T (Y \ B) l (E.erase (a + (#B : ZMod 4))) else 0) else 0) +
        ∑ y ∈ B, ρ y * path T (T y) 1 (B.erase y) *
          (if a + ((#(B.erase y) : ZMod 4) + 1) ∈ E then
            F T ((Y.erase y) \ (B.erase y)) l (E.erase (a + ((#(B.erase y) : ZMod 4) + 1)))
              else 0) := by
      intro B hB
      rw [path_eq, add_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun y hy => ?_
        have h3 : (#(B.erase y) : ZMod 4) + 1 = (#B : ZMod 4) := by
          have := Finset.card_erase_add_one hy
          exact_mod_cast congrArg (Nat.cast (R := ZMod 4)) this
        have h4 : (Y.erase y) \ (B.erase y) = Y \ B := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨h6, fun h8 => h7 ⟨h5, h8⟩⟩
          · rintro ⟨h5, h6⟩; exact ⟨⟨fun h7 => h6 (h7 ▸ hy), h5⟩, fun h7 => h6 h7.2⟩
        rw [h3, h4]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' Y.powerset ∅]
    simp

/-- Without beginnings and ends the sum is divisible by four, because the classes can be rotated. -/
theorem F_nil (h4 : (4 : R) = 0) (T : V → V → R) (Y : Finset V) :
    F T Y [] ∅ = if Y = ∅ then 1 else 0 := by
  split_ifs with hY
  · subst hY
    have : Cl (∅ : Finset V) = {0} := by
      ext c
      rw [mem_Cl, Finset.mem_singleton]
      constructor
      · intro h; funext v; exact h v (Finset.notMem_empty v)
      · rintro rfl v _; rfl
    unfold F
    rw [this]
    simp [pts]
  · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.2 hY
    set f : (V → ZMod 4) → R := fun c =>
      per (([] ++ pts T Y c).map (rowOf c)) (Y.disjSum (∅ : Finset (ZMod 4))) with hf
    have key : ∀ a : ZMod 4, ∑ c ∈ Cl Y with c y₀ = a, f c = ∑ c ∈ Cl Y with c y₀ = 0, f c := by
      intro a
      refine (Finset.sum_nbij' (fun c v => if v ∈ Y then c v + a else 0)
        (fun c v => if v ∈ Y then c v - a else 0) ?_ ?_ ?_ ?_ ?_).symm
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
      · intro c _
        simp only [hf, List.nil_append, pts, List.map_map]
        refine per_map_congr _ _ _ _ fun x hx z hz => ?_
        rw [Finset.mem_toList] at hx
        rcases z with z | j
        · rw [Finset.inl_mem_disjSum] at hz
          simp only [rowOf, Function.comp, Sum.elim_inl, ite_eq_left hx, ite_eq_left hz]
          have : (c z + a = c x + a + 1) ↔ (c z = c x + 1) := by
            constructor
            · intro h; linear_combination h
            · intro h; linear_combination h
          simp only [this]
        · simp at hz
    have : F T Y [] ∅ = ∑ a : ZMod 4, ∑ c ∈ Cl Y with c y₀ = a, f c :=
      (Finset.sum_fiberwise (Cl Y) (fun c => c y₀) f).symm
    rw [this, Finset.sum_congr rfl fun a _ => key a, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have h5 : ((4 : ℕ) : R) = 0 := by exact_mod_cast h4
    rw [h5, zero_mul]

end Classes

end TournamentParity
