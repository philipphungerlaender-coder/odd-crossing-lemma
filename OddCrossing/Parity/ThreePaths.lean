import OddCrossing.Parity.Counting

/-! Three disjoint directed paths with beginnings in three different classes. If the three paths have the same rows, then their number is even.
The number for a second sink is computed with the theorem of Rédei. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

/-! ### Three paths -/

section Triples

variable {V : Type*} [DecidableEq V]

/-- The ordered divisions of `Y` into three sets. -/
def tri (Y : Finset V) : Finset (Finset V × Finset V × Finset V) :=
  (Y.powerset ×ˢ Y.powerset ×ˢ Y.powerset).filter fun t =>
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧ t.1 ∪ t.2.1 ∪ t.2.2 = Y

lemma mem_tri {Y A B C : Finset V} : (A, B, C) ∈ tri Y ↔
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Y := by
  unfold tri
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1, h2, h3, h4⟩
    simp only [Finset.mem_product, Finset.mem_powerset]
    subst h4
    exact ⟨fun v hv => by simp [hv], fun v hv => by simp [hv], fun v hv => by simp [hv]⟩

lemma sum_tri {M : Type*} [AddCommMonoid M] (Y : Finset V)
    (Ψ : Finset V → Finset V → Finset V → M) :
    ∑ A ∈ Y.powerset, ∑ B ∈ (Y \ A).powerset, Ψ A B ((Y \ A) \ B) =
      ∑ t ∈ tri Y, Ψ t.1 t.2.1 t.2.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => (p.1, p.2, (Y \ p.1) \ p.2)) (fun t => ⟨t.1, t.2.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    rw [mem_tri]
    refine ⟨Finset.disjoint_of_subset_right h.2 Finset.disjoint_sdiff,
      Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff,
      Finset.disjoint_sdiff, ?_⟩
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have h1 := @h.1 v
    have h2 := @h.2 v
    rw [Finset.mem_sdiff] at h2
    tauto
  · rintro ⟨A, B, C⟩ h
    rw [mem_tri] at h
    obtain ⟨h1, h2, h3, rfl⟩ := h
    simp only [Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨fun v hv => by simp [hv], fun v hv => ?_⟩
    rw [Finset.mem_sdiff]
    exact ⟨by simp [hv], fun h => Finset.disjoint_left.1 h1 h hv⟩
  · rintro ⟨A, B⟩ _; rfl
  · rintro ⟨A, B, C⟩ h
    rw [mem_tri] at h
    obtain ⟨h1, h2, h3, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have h4 : v ∈ A → v ∉ C := fun h => Finset.disjoint_left.1 h2 h
    have h5 : v ∈ B → v ∉ C := fun h => Finset.disjoint_left.1 h3 h
    tauto
  · rintro ⟨A, B⟩ _; rfl

/-- The first two sets are exchanged. -/
lemma tri_swap (Y : Finset V) (Ψ : Finset V → Finset V → Finset V → ZMod 2)
    (h : ∀ A B C, Ψ A B C = Ψ B A C) (h0 : ∀ C, Ψ ∅ ∅ C = 0) :
    ∑ t ∈ tri Y, Ψ t.1 t.2.1 t.2.2 = 0 := by
  refine Finset.sum_involution (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B, C⟩ _
    simp only
    rw [h B A C]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨A, B, C⟩ ht hne heq
    simp only [Prod.mk.injEq] at heq
    rw [mem_tri] at ht
    obtain ⟨h1, _, _, _⟩ := ht
    have h2 : B = A := heq.1
    subst h2
    have h3 : B = ∅ := by simpa using h1
    subst h3
    exact hne (h0 C)
  · rintro ⟨A, B, C⟩ ht
    rw [mem_tri] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ht
    exact ⟨h1.symm, h3, h2, by rw [Finset.union_comm B A]; exact h4⟩
  · rintro ⟨A, B, C⟩ _; rfl

/-- The three sets are rotated. -/
lemma tri_rot {M : Type*} [AddCommMonoid M] (Y : Finset V)
    (Ψ : Finset V → Finset V → Finset V → M) :
    ∑ t ∈ tri Y, Ψ t.2.2 t.1 t.2.1 = ∑ t ∈ tri Y, Ψ t.1 t.2.1 t.2.2 := by
  refine Finset.sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B, C⟩ ht
    rw [mem_tri] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ht
    refine ⟨h2.symm, h3.symm, h1, ?_⟩
    rw [← h4]; ext v; simp only [Finset.mem_union]; tauto
  · rintro ⟨A, B, C⟩ ht
    rw [mem_tri] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ht
    refine ⟨h3, h1.symm, h2.symm, ?_⟩
    rw [← h4]; ext v; simp only [Finset.mem_union]; tauto
  · rintro ⟨A, B, C⟩ _; rfl
  · rintro ⟨A, B, C⟩ _; rfl
  · rintro ⟨A, B, C⟩ _; rfl

lemma tri_card {Y A B C : Finset V} (h : (A, B, C) ∈ tri Y) :
    (#A : ZMod 4) + (#B : ZMod 4) + (#C : ZMod 4) = (#Y : ZMod 4) := by
  rw [mem_tri] at h
  obtain ⟨h1, h2, h3, rfl⟩ := h
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h2, h3⟩),
    Finset.card_union_of_disjoint h1]
  push_cast; ring

/-- Three sets with the same role: if the condition for the lengths is `a = b` up to a rotation, then the sum is zero. -/
theorem tri_vanish (Y : Finset V) (h : Finset V → ZMod 2) (h0 : h ∅ = 0)
    (G g : ZMod 4 → ZMod 4 → ZMod 4 → ZMod 2)
    (hG : ∀ a b c : ZMod 4, a + b + c = (#Y : ZMod 4) →
      G a b c = (if a = b then 1 else 0) + g a b c + g c a b) :
    ∑ t ∈ tri Y, h t.1 * h t.2.1 * h t.2.2 * G (#t.1) (#t.2.1) (#t.2.2) = 0 := by
  have h1 : ∀ t ∈ tri Y, h t.1 * h t.2.1 * h t.2.2 * G (#t.1) (#t.2.1) (#t.2.2) =
      h t.1 * h t.2.1 * h t.2.2 * (if (#t.1 : ZMod 4) = (#t.2.1 : ZMod 4) then 1 else 0) +
      (h t.1 * h t.2.1 * h t.2.2 * g (#t.1) (#t.2.1) (#t.2.2) +
        h t.2.2 * h t.1 * h t.2.1 * g (#t.2.2) (#t.1) (#t.2.1)) := by
    rintro ⟨A, B, C⟩ ht
    simp only
    rw [hG _ _ _ (tri_card ht)]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    tri_rot Y (fun A B C => h A * h B * h C * g (#A) (#B) (#C)),
    CharTwo.add_self_eq_zero, add_zero]
  refine tri_swap Y (fun A B C => h A * h B * h C *
    (if (#A : ZMod 4) = (#B : ZMod 4) then 1 else 0)) ?_ ?_
  · intro A B C
    simp only [eq_comm (a := (#A : ZMod 4))]
    ring
  · intro C
    simp only [h0, zero_mul]

end Triples

section Three

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The condition for the lengths, for three beginnings in the classes `0`, `1`, `2` and the ends `E`. -/
def GE (E : Finset (ZMod 4)) (a b c : ZMod 4) : ZMod 2 :=
  if a ∈ E ∧ (1 + b ∈ E ∧ 1 + b ≠ a) ∧ (2 + c ∈ E ∧ 2 + c ≠ a ∧ 2 + c ≠ 1 + b) then 1 else 0

lemma four_eq_zero2 : (4 : ZMod 2) = 0 := by decide

/-- For three beginnings the sum is a sum over three paths. -/
theorem F_three (T : V → V → ZMod 2) (Y : Finset V) (E : Finset (ZMod 4)) (hE : #E = 3)
    (ρ₀ ρ₁ ρ₂ : V → ZMod 2) (κ₀ κ₁ κ₂ : ZMod 2) :
    F T Y [(0, ρ₀, κ₀), (1, ρ₁, κ₁), (2, ρ₂, κ₂)] E =
      ∑ t ∈ tri Y, path T ρ₀ κ₀ t.1 * path T ρ₁ κ₁ t.2.1 * path T ρ₂ κ₂ t.2.2 *
        GE E (#t.1) (#t.2.1) (#t.2.2) := by
  rw [← sum_tri Y (fun A B C => path T ρ₀ κ₀ A * path T ρ₁ κ₁ B * path T ρ₂ κ₂ C *
        GE E (#A) (#B) (#C))]
  rw [F_path _ _ _ _ Y rfl]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [zero_add]
  split_ifs with h1
  · rw [F_path _ _ _ _ (Y \ A) rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs with h2
    · set Z := (Y \ A) \ B with hZ
      rw [F_path _ _ _ _ Z rfl, Finset.sum_eq_single_of_mem Z (Finset.mem_powerset_self Z)]
      · have h2' := Finset.mem_of_mem_erase h2
        have h2'' := Finset.ne_of_mem_erase h2
        by_cases h3 : 2 + (#Z : ZMod 4) ∈ (E.erase (#A : ZMod 4)).erase (1 + (#B : ZMod 4))
        · have h4 : ((E.erase (#A : ZMod 4)).erase (1 + (#B : ZMod 4))).erase
              (2 + (#Z : ZMod 4)) = ∅ := by
            rw [← Finset.card_eq_zero, Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2,
              Finset.card_erase_of_mem h1, hE]
          rw [ite_eq_left h3, h4, F_nil four_eq_zero2, Finset.sdiff_self, ite_eq_left rfl]
          have h5 := Finset.ne_of_mem_erase h3
          have h6 := Finset.mem_of_mem_erase h3
          unfold GE
          rw [ite_eq_left ⟨h1, ⟨h2', h2''⟩, Finset.mem_of_mem_erase h6, Finset.ne_of_mem_erase h6, h5⟩]
          ring
        · rw [ite_eq_right h3]
          unfold GE
          rw [ite_eq_right]
          · ring
          · rintro ⟨_, _, h5, h6, h7⟩
            exact h3 (Finset.mem_erase.2 ⟨h7, Finset.mem_erase.2 ⟨h6, h5⟩⟩)
      · intro C hC hCZ
        rw [Finset.mem_powerset] at hC
        split_ifs with h3
        · have h4 : ((E.erase (#A : ZMod 4)).erase (1 + (#B : ZMod 4))).erase
              (2 + (#C : ZMod 4)) = ∅ := by
            rw [← Finset.card_eq_zero, Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2,
              Finset.card_erase_of_mem h1, hE]
          have h5 : Z \ C ≠ ∅ := by
            intro h6
            rw [Finset.sdiff_eq_empty_iff_subset] at h6
            exact hCZ (Finset.Subset.antisymm hC h6)
          rw [h4, F_nil four_eq_zero2, ite_eq_right h5, mul_zero]
        · rw [mul_zero]
    · unfold GE
      rw [ite_eq_right]
      · ring
      · rintro ⟨_, ⟨h5, h6⟩, _⟩
        exact h2 (Finset.mem_erase.2 ⟨h6, h5⟩)
  · rw [mul_zero]
    symm
    refine Finset.sum_eq_zero fun B _ => ?_
    unfold GE
    rw [ite_eq_right]
    · ring
    · rintro ⟨h5, _⟩
      exact h1 h5

/-- **Three equal beginnings, for any matrix**: the sum is zero modulo two. -/
theorem F_flip (T : V → V → ZMod 2) (Y : Finset V) (hY : #Y % 4 = 3) (ρ : V → ZMod 2) :
    F T Y [(0, ρ, 0), (1, ρ, 0), (2, ρ, 0)] {1, 2, 3} = 0 := by
  rw [F_three T Y {1, 2, 3} (by decide)]
  refine tri_vanish Y (path T ρ 0) (path_empty _ _ _) (GE {1, 2, 3})
    (fun a b c => if (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 3 ∧ c = 1)
      then 1 else 0) ?_
  have h1 : (#Y : ZMod 4) = 3 := by
    have := (ZMod.natCast_eq_natCast_iff' (#Y) 3 4).2 (by rw [hY])
    simpa using this
  rw [h1]
  decide

/-- The number of the subsets with a given size modulo four. -/
lemma sum_card_step {f : ZMod 4 → ZMod 2} {Y : Finset V} {u : V} (hu : u ∈ Y) :
    ∑ C ∈ Y.powerset, f (#C) = ∑ C ∈ (Y.erase u).powerset, (f (#C) + f ((#C : ZMod 4) + 1)) := by
  rw [sum_powerset_split hu]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_powerset] at hC
  have h2 : u ∉ C := fun h => Finset.notMem_erase u Y (hC h)
  rw [Finset.card_insert_of_notMem h2]
  push_cast; rfl

lemma sum_card4 (f : ZMod 4 → ZMod 2) (Y : Finset V) (hY : 4 ≤ #Y) :
    ∑ C ∈ Y.powerset, f (#C) = 0 := by
  obtain ⟨u₁, h1⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
  have c1 := Finset.card_erase_of_mem h1
  obtain ⟨u₂, h2⟩ : (Y.erase u₁).Nonempty := Finset.card_pos.1 (by omega)
  have c2 := Finset.card_erase_of_mem h2
  obtain ⟨u₃, h3⟩ : ((Y.erase u₁).erase u₂).Nonempty := Finset.card_pos.1 (by omega)
  have c3 := Finset.card_erase_of_mem h3
  obtain ⟨u₄, h4⟩ : (((Y.erase u₁).erase u₂).erase u₃).Nonempty := Finset.card_pos.1 (by omega)
  rw [sum_card_step h1, sum_card_step (f := fun x => f x + f (x + 1)) h2,
    sum_card_step (f := fun x => f x + f (x + 1) + (f (x + 1) + f (x + 1 + 1))) h3,
    sum_card_step (f := fun x => f x + f (x + 1) + (f (x + 1) + f (x + 1 + 1)) +
      (f (x + 1) + f (x + 1 + 1) + (f (x + 1 + 1) + f (x + 1 + 1 + 1)))) h4]
  refine Finset.sum_eq_zero fun C _ => ?_
  have h5 : (#C : ZMod 4) + 1 + 1 + 1 + 1 = #C := by
    have : (4 : ZMod 4) = 0 := by decide
    linear_combination this
  rw [h5]
  have h6 : (2 : ZMod 2) = 0 := by decide
  linear_combination (f (#C) + 2 * f ((#C : ZMod 4) + 1) + 3 * f ((#C : ZMod 4) + 1 + 1) +
    2 * f ((#C : ZMod 4) + 1 + 1 + 1)) * h6

/-- **The value for a second sink.** -/
theorem F_sink (T : V → V → ZMod 2) (Y : Finset V)
    (hT : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → T x y + T y x = 1) (hY : #Y % 4 = 2) (hY4 : 4 ≤ #Y) :
    F T Y [(0, fun _ => 1, 1), (1, fun _ => 1, 0), (2, fun _ => 1, 0)] {0, 2, 3} = 1 := by
  have hYc : (#Y : ZMod 4) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff' (#Y) 2 4).2 (by rw [hY])
    simpa using this
  set h : Finset V → ZMod 2 := path T (fun _ => 1) 0 with hh
  have h0 : h ∅ = 0 := path_empty _ _ _
  have hR : ∀ B ⊆ Y, h B = if B = ∅ then 0 else 1 := fun B hB => redei' T Y hT B hB
  have hsplit : ∀ A, path T (fun _ => 1) 1 A = h A + if A = ∅ then 1 else 0 := by
    intro A
    simp only [hh]
    rw [path_eq T _ 1, path_eq T _ 0]
    split_ifs <;> ring
  rw [F_three T Y {0, 2, 3} (by decide)]
  have h1 : ∀ t ∈ tri Y, path T (fun _ => 1) 1 t.1 * path T (fun _ => 1) 0 t.2.1 *
      path T (fun _ => 1) 0 t.2.2 * GE {0, 2, 3} (#t.1) (#t.2.1) (#t.2.2) =
      h t.1 * h t.2.1 * h t.2.2 * GE {0, 2, 3} (#t.1) (#t.2.1) (#t.2.2) +
      (if t.1 = ∅ then h t.2.1 * h t.2.2 * GE {0, 2, 3} 0 (#t.2.1) (#t.2.2) else 0) := by
    rintro ⟨A, B, C⟩ _
    simp only
    rw [hsplit A]
    split_ifs with hA
    · subst hA
      rw [h0]
      simp [hh]
    · ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    tri_vanish Y h h0 (GE {0, 2, 3})
      (fun a b c => if (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨
        (a = 2 ∧ b = 3 ∧ c = 1) then 1 else 0) (by rw [hYc]; decide), zero_add,
    ← sum_tri Y (fun A B C => if A = ∅ then h B * h C * GE {0, 2, 3} 0 (#B) (#C) else 0),
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset Y)]
  · rw [Finset.sdiff_empty]
    simp only [ite_true]
    obtain ⟨u, hu⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
    have h2 : ∀ B ∈ Y.powerset, h B * h (Y \ B) * GE {0, 2, 3} 0 (#B) (#(Y \ B)) =
        h B * h (Y \ B) * (if (#B : ZMod 4) = 1 ∧ (#(Y \ B) : ZMod 4) = 1 then 1 else 0) +
        ((if (#B : ZMod 4) = 2 then 1 else 0) + if B = Y then 1 else 0) := by
      intro B hB
      rw [Finset.mem_powerset] at hB
      have h3 : (#B : ZMod 4) + (#(Y \ B) : ZMod 4) = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hB
        rw [← hYc, ← this]; push_cast; ring
      have h4 : ∀ b c : ZMod 4, b + c = 2 → GE {0, 2, 3} 0 b c =
          (if b = 1 ∧ c = 1 then 1 else 0) + if b = 2 then 1 else 0 := by decide
      rw [h4 _ _ h3, mul_add]
      congr 1
      rw [hR B hB, hR (Y \ B) Finset.sdiff_subset]
      by_cases h5 : (#B : ZMod 4) = 2
      · rw [ite_eq_left h5]
        have h6 : B ≠ ∅ := by
          rintro rfl
          simp at h5
          exact absurd h5 (by decide)
        rw [ite_eq_right h6]
        by_cases h7 : B = Y
        · subst h7
          simp
          decide
        · have h8 : Y \ B ≠ ∅ := by
            intro h9
            rw [Finset.sdiff_eq_empty_iff_subset] at h9
            exact h7 (Finset.Subset.antisymm hB h9)
          rw [ite_eq_right h8, ite_eq_right h7]; ring
      · rw [ite_eq_right h5]
        have h7 : B ≠ Y := by
          rintro rfl
          exact h5 hYc
        rw [ite_eq_right h7]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_card4 (fun x => if x = 2 then 1 else 0) Y hY4, Finset.sum_ite_eq' _ Y,
      ite_eq_left (Finset.mem_powerset_self Y), zero_add, sum_powerset_symm' hu]
    · rw [two_eq_zero', zero_mul, zero_add]
    · intro A hA
      simp only [Finset.sdiff_sdiff_eq_self hA, and_comm (a := (#A : ZMod 4) = 1)]
      ring
  · intro A _ hA
    refine Finset.sum_eq_zero fun B _ => ?_
    rw [ite_eq_right hA]

end Three

end TournamentParity
