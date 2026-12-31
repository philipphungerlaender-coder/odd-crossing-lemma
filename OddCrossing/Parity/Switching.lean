import OddCrossing.Parity.Chains

/-! Permanents as sums over bijections. Modulo two the value of a pair of sets is a permanent with one additional row and one additional column.
It does not change if the tournament is switched, that is, if all arcs between a set of vertices and its complement are reversed. So one of the
vertices can be a sink. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

/-! ### Permanents as sums over bijections -/

section Equivs

variable {V : Type*} [DecidableEq V] {R : Type*} [CommSemiring R]

/-- The sum over all bijections from `X` to `Y`. -/
def eqSum (f : V → V → R) (X Y : Finset V) : R :=
  ∑ φ : {v // v ∈ X} ≃ {v // v ∈ Y}, ∏ a, f a.1 (φ a).1

lemma eqSum_empty (f : V → V → R) (Y : Finset V) :
    eqSum f ∅ Y = if Y = ∅ then 1 else 0 := by
  unfold eqSum
  split_ifs with h
  · subst h
    have : IsEmpty {v // v ∈ (∅ : Finset V)} := ⟨fun a => Finset.notMem_empty _ a.2⟩
    have : Unique ({v // v ∈ (∅ : Finset V)} ≃ {v // v ∈ (∅ : Finset V)}) :=
      ⟨⟨Equiv.refl _⟩, fun a => Equiv.ext fun b => isEmptyElim b⟩
    simp
  · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 h
    have : IsEmpty ({v // v ∈ (∅ : Finset V)} ≃ {v // v ∈ Y}) :=
      ⟨fun e => Finset.notMem_empty _ (e.symm ⟨y, hy⟩).2⟩
    simp

/-- The set `Y \ {y}` as a subtype. -/
def eraseEquiv (Y : Finset V) (y : {v // v ∈ Y}) :
    {b : {v // v ∈ Y} // b ≠ y} ≃ {v // v ∈ Y.erase y.1} where
  toFun b := ⟨b.1.1, Finset.mem_erase.2 ⟨fun h => b.2 (Subtype.ext h), b.1.2⟩⟩
  invFun b := ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
    fun h => Finset.ne_of_mem_erase b.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma eqSum_insert (f : V → V → R) {x : V} {X : Finset V} (hx : x ∉ X) (Y : Finset V) :
    eqSum f (insert x X) Y = ∑ y ∈ Y, f x y * eqSum f X (Y.erase y) := by
  unfold eqSum
  set e₁ : {v // v ∈ insert x X} ≃ Option {v // v ∈ X} := Finset.subtypeInsertEquivOption hx
    with he₁
  have h1 : ∑ φ : {v // v ∈ insert x X} ≃ {v // v ∈ Y}, ∏ a, f a.1 (φ a).1 =
      ∑ ψ : Option {v // v ∈ X} ≃ {v // v ∈ Y},
        f x (ψ none).1 * ∏ a : {v // v ∈ X}, f a.1 (ψ (some a)).1 := by
    refine Fintype.sum_equiv (Equiv.equivCongr e₁ (Equiv.refl _)) _ _ fun φ => ?_
    have h2 : ∏ a, f a.1 (φ a).1 =
        ∏ o : Option {v // v ∈ X}, f (e₁.symm o).1 (φ (e₁.symm o)).1 :=
      Fintype.prod_equiv e₁ _ _ fun a => by simp
    rw [h2, Fintype.prod_option]
    congr 1
  rw [h1, ← Finset.sum_fiberwise univ (fun ψ : Option {v // v ∈ X} ≃ {v // v ∈ Y} => ψ none),
    ← Finset.sum_coe_sort Y (fun y => f x y *
      ∑ φ : {v // v ∈ X} ≃ {v // v ∈ Y.erase y}, ∏ a, f a.1 (φ a).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : ∑ ψ : Option {v // v ∈ X} ≃ {v // v ∈ Y} with ψ none = y,
      f x (ψ none).1 * ∏ a : {v // v ∈ X}, f a.1 (ψ (some a)).1 =
      ∑ p : {ψ : Option {v // v ∈ X} ≃ {v // v ∈ Y} // ψ none = y},
        f x y.1 * ∏ a : {v // v ∈ X}, f a.1 (p.1 (some a)).1 := by
    rw [Finset.sum_subtype (p := fun ψ : Option {v // v ∈ X} ≃ {v // v ∈ Y} => ψ none = y)
      _ (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [p.2]
  rw [h3, ← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv ((Equiv.optionSubtype y).trans
    (Equiv.equivCongr (Equiv.refl _) (eraseEquiv Y y))) _ _ fun p => ?_
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1

/-- The recursive permanent is the sum over all bijections. -/
theorem per_eq_eqSum (f : V → V → R) (X : Finset V) :
    ∀ Y, per (X.toList.map f) Y = eqSum f X Y := by
  induction X using Finset.induction_on with
  | empty => intro Y; rw [eqSum_empty]; simp
  | insert x X hx ih =>
    intro Y
    rw [per_perm ((Finset.toList_insert hx).map f), List.map_cons, per_cons, eqSum_insert f hx]
    exact Finset.sum_congr rfl fun y _ => by rw [ih]

lemma eqSum_symm (f : V → V → R) (X Y : Finset V) :
    eqSum f X Y = eqSum (fun y x => f x y) Y X := by
  unfold eqSum
  refine Fintype.sum_equiv (Equiv.symmEquiv _ _) _ _ fun φ => ?_
  exact Fintype.prod_equiv φ _ _ fun a => by simp [Equiv.symmEquiv]

lemma per_transpose (f : V → V → R) (X Y : Finset V) :
    per (X.toList.map f) Y = per (Y.toList.map fun y x => f x y) X := by
  rw [per_eq_eqSum, per_eq_eqSum, eqSum_symm]

end Equivs

/-! ### Characteristic two: the value of a pair of sets, and switching -/

section Border

variable {V : Type*} [DecidableEq V]

section Semi

variable {R : Type*} [CommSemiring R]

/-- The permanent with an additional column of ones. -/
def dd : List (V → R) → Finset V → R
  | [], _ => 0
  | ρ :: l, B => per l B + ∑ y ∈ B, ρ y * dd l (B.erase y)

lemma erase_inl' {κ : Type*} [DecidableEq κ] (Y : Finset V) (E : Finset κ) (y : V) :
    (Y.disjSum E).erase (Sum.inl y) = (Y.erase y).disjSum E := by
  ext (v | j) <;> simp

lemma erase_inr' {κ : Type*} [DecidableEq κ] (Y : Finset V) (E : Finset κ) (j : κ) :
    (Y.disjSum E).erase (Sum.inr j) = Y.disjSum (E.erase j) := by
  ext (v | j) <;> simp

lemma per_ext_empty (l : List (V → R)) (κ : R) (B : Finset V) :
    per (l.map fun ρ => Sum.elim ρ fun _ : Unit => κ) (B.disjSum ∅) = per l B := by
  induction l generalizing B with
  | nil => simp
  | cons ρ l ih =>
    simp only [List.map_cons, per_cons, Finset.sum_disjSum, Finset.sum_empty, add_zero, Sum.elim_inl,
      erase_inl', ih]

lemma per_ext (l : List (V → R)) (B : Finset V) :
    per (l.map fun ρ => Sum.elim ρ fun _ : Unit => 1) (B.disjSum {()}) = dd l B := by
  induction l generalizing B with
  | nil =>
    rw [List.map_nil, per_nil, ite_eq_right]
    · rfl
    · exact Finset.ne_empty_of_mem (Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self ()))
  | cons ρ l ih =>
    simp only [List.map_cons, per_cons, Finset.sum_disjSum, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, erase_inl', erase_inr', ih, one_mul, dd]
    rw [add_comm]
    congr 1
    rw [Finset.erase_singleton, per_ext_empty]

end Semi

lemma sum_symm_zero (B : Finset V) (f : V → V → ZMod 2) (h : ∀ y z, f y z = f z y) :
    ∑ y ∈ B, ∑ z ∈ B.erase y, f y z = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ _
    simp only
    rw [h z y]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨y, z⟩ hp _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact hp.2.1 heq.1
  · rintro ⟨y, z⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, fun h' => hp.2.1 h'.symm, hp.1⟩
  · rintro ⟨y, z⟩ _
    rfl

/-- Two rows of ones cancel. -/
lemma sum_per_zero (l : List (V → ZMod 2)) (B : Finset V) :
    ∑ y ∈ B, ∑ z ∈ B.erase y, per l ((B.erase y).erase z) = 0 :=
  sum_symm_zero B _ fun y z => by rw [Finset.erase_right_comm]

lemma sum_dd_zero (l : List (V → ZMod 2)) (B : Finset V) :
    ∑ y ∈ B, ∑ z ∈ B.erase y, dd l ((B.erase y).erase z) = 0 :=
  sum_symm_zero B _ fun y z => by rw [Finset.erase_right_comm]

/-- All entries are changed by one. -/
lemma per_add_one (l : List (V → ZMod 2)) (B : Finset V) :
    per (l.map fun ρ y => ρ y + 1) B = per l B + ∑ y ∈ B, dd l (B.erase y) := by
  induction l generalizing B with
  | nil => simp [dd]
  | cons ρ l ih =>
    simp only [List.map_cons, per_cons, dd, ih, Finset.sum_add_distrib]
    have h1 : ∑ y ∈ B, (ρ y + 1) * (per l (B.erase y) + ∑ z ∈ B.erase y, dd l ((B.erase y).erase z)) =
        ∑ y ∈ B, ρ y * per l (B.erase y) + ∑ y ∈ B, per l (B.erase y) +
        ∑ y ∈ B, ∑ z ∈ B.erase y, ρ y * dd l ((B.erase y).erase z) +
        ∑ y ∈ B, ∑ z ∈ B.erase y, dd l ((B.erase y).erase z) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
      ring
    rw [h1, sum_dd_zero, add_zero, sum_erase_comm B fun y z => ρ y * dd l ((B.erase y).erase z)]
    rw [add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.erase_right_comm]

section Rows

variable {ι : Type*}

lemma sum_per_shift (M : ι → V → ZMod 2) (a : ι → ZMod 2) (l : List ι) (B : Finset V) :
    ∑ y ∈ B, per (l.map fun i z => M i z + a i) (B.erase y) =
      ∑ y ∈ B, per (l.map M) (B.erase y) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, per_cons]
    have h1 : ∀ N : List (V → ZMod 2), ∀ ρ : V → ZMod 2,
        ∑ y ∈ B, ∑ z ∈ B.erase y, ρ z * per N ((B.erase y).erase z) =
        ∑ z ∈ B, ρ z * ∑ y ∈ B.erase z, per N ((B.erase z).erase y) := by
      intro N ρ
      rw [sum_erase_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.erase_right_comm]
    rw [h1, h1]
    simp only [ih, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, sum_per_zero, mul_zero, add_zero]

lemma sum_dd_shift (M : ι → V → ZMod 2) (a : ι → ZMod 2) (l : List ι) (B : Finset V) :
    ∑ y ∈ B, dd (l.map fun i z => M i z + a i) (B.erase y) =
      ∑ y ∈ B, dd (l.map M) (B.erase y) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, dd, Finset.sum_add_distrib]
    rw [sum_per_shift]
    congr 1
    have h1 : ∀ N : List (V → ZMod 2), ∀ ρ : V → ZMod 2,
        ∑ y ∈ B, ∑ z ∈ B.erase y, ρ z * dd N ((B.erase y).erase z) =
        ∑ z ∈ B, ρ z * ∑ y ∈ B.erase z, dd N ((B.erase z).erase y) := by
      intro N ρ
      rw [sum_erase_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.erase_right_comm]
    rw [h1, h1]
    simp only [ih, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, sum_dd_zero, mul_zero, add_zero]

end Rows

/-- The value of the pair `X`, `Y` for a matrix over `ZMod 2`: the sum for the two directions. -/
noncomputable def bv (M : V → V → ZMod 2) (X Y : Finset V) : ZMod 2 :=
  per (X.toList.map M) Y + per (X.toList.map fun x y => M x y + 1) Y

lemma bv_eq_dd (M : V → V → ZMod 2) (X Y : Finset V) :
    bv M X Y = ∑ y ∈ Y, dd (X.toList.map M) (Y.erase y) := by
  unfold bv
  have h := per_add_one (X.toList.map M) Y
  rw [List.map_map] at h
  change per (X.toList.map fun x y => M x y + 1) Y = _ at h
  rw [h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma bv_row (M : V → V → ZMod 2) (a : V → ZMod 2) (X Y : Finset V) :
    bv (fun x y => M x y + a x) X Y = bv M X Y := by
  rw [bv_eq_dd, bv_eq_dd, sum_dd_shift]

lemma bv_transpose (M : V → V → ZMod 2) (X Y : Finset V) :
    bv M X Y = bv (fun y x => M x y) Y X := by
  unfold bv
  rw [per_transpose, per_transpose (fun x y => M x y + 1)]

/-- **Switching** does not change the value of a pair. -/
theorem bv_switch (M : V → V → ZMod 2) (a : V → ZMod 2) (X Y : Finset V) :
    bv (fun x y => M x y + a x + a y) X Y = bv M X Y := by
  have h1 : (fun x y => M x y + a x + a y) = fun x y => (M x y + a y) + a x := by
    funext x y; ring
  rw [h1, bv_row (fun x y => M x y + a y), bv_transpose,
    bv_row (fun y x => M x y) a, ← bv_transpose]

/-- The value as a permanent with an additional row and an additional column. -/
lemma per_border (M : V → V → ZMod 2) (X Y : Finset V) :
    per ((Sum.elim (fun _ => 1) fun _ : Unit => 0) ::
      X.toList.map fun x => Sum.elim (M x) fun _ : Unit => 1) (Y.disjSum {()}) = bv M X Y := by
  have h : (X.toList.map fun x => Sum.elim (M x) fun _ : Unit => (1 : ZMod 2)) =
      (X.toList.map M).map fun ρ => Sum.elim ρ fun _ : Unit => 1 := by
    rw [List.map_map]; rfl
  rw [per_cons, Finset.sum_disjSum, bv_eq_dd, h]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, one_mul,
    erase_inl', per_ext]

/-- New names for the columns by a map that is injective on `B`. -/
lemma per_image {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Type*} [CommSemiring R]
    (e : β → α) (l : List (α → R)) (B : Finset β) (he : Set.InjOn e B) :
    per l (B.image e) = per (l.map fun ρ y => ρ (e y)) B := by
  induction l generalizing B with
  | nil => simp
  | cons ρ l ih =>
    simp only [List.map_cons, per_cons]
    rw [Finset.sum_image he]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 : (B.image e).erase (e y) = (B.erase y).image e := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨h2, w, h3, rfl⟩
        exact ⟨w, ⟨fun h => h2 (h ▸ rfl), h3⟩, rfl⟩
      · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
        exact ⟨fun h => h2 (he h3 hy h), w, h3, rfl⟩
    rw [h1, ih _ (he.mono (by exact_mod_cast Finset.erase_subset _ _))]

/-- If `z` is a sink, then the value with `z` in `Y` is an ordinary permanent, and `z` has the role of the additional column. -/
lemma per_sink (M : V → V → ZMod 2) (k z : V) (X Y : Finset V) (hk : k ∉ X) (hz : z ∉ Y)
    (hM : ∀ x ∈ insert k X, M x z = 1) :
    per ((Sum.elim (M k) fun _ : Unit => 1) ::
      X.toList.map fun x => Sum.elim (M x) fun _ : Unit => 1) (Y.disjSum {()}) =
      bv M (insert k X) (insert z Y) := by
  have h0 : per ((insert k X).toList.map fun x y => M x y + 1) (insert z Y) = 0 := by
    refine per_zero_of_col (Finset.mem_insert_self z Y) fun ρ hρ => ?_
    rw [List.mem_map] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    rw [Finset.mem_toList] at hx
    simp only [hM x hx]
    decide
  unfold bv
  rw [h0, add_zero]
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
  rw [h1, per_image _ _ _ h2, List.map_map,
    per_perm ((Finset.toList_insert hk).map _), List.map_cons]
  have h3 : ∀ x ∈ k :: X.toList, ∀ y ∈ Y.disjSum {()},
      (Sum.elim (M x) fun _ : Unit => 1) y = M x ((Sum.elim id fun _ : Unit => z) y) := by
    intro x hx y _
    rcases y with y | y
    · rfl
    · simp only [Sum.elim_inr]
      rw [hM x]
      rw [List.mem_cons, Finset.mem_toList] at hx
      rwa [Finset.mem_insert]
  have h4 := per_map_congr (k :: X.toList) (fun x => Sum.elim (M x) fun _ : Unit => 1)
    (fun x y => M x ((Sum.elim id fun _ : Unit => z) y)) (Y.disjSum {()}) h3
  rw [List.map_cons, List.map_cons] at h4
  exact h4

end Border

end TournamentParity
