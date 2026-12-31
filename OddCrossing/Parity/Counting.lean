import OddCrossing.Parity.Redei

/-! Sums over subsets, and the sum over all divisions into four classes with four beginnings: two legs of a vertex `k` and two free paths. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Counting

variable {V : Type*} [DecidableEq V]

/-- Two disjoint subsets of `Y` are the same as a subset `U` of `Y` and a subset `A` of `U`. -/
lemma sum_chain {M : Type*} [AddCommMonoid M] (Y : Finset V) (g : Finset V → Finset V → M) :
    ∑ B ∈ Y.powerset, ∑ C ∈ (Y \ B).powerset, g B C =
      ∑ U ∈ Y.powerset, ∑ A ∈ U.powerset, g A (U \ A) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 ∪ p.2, p.1⟩) (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, C⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨U, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _)⟩
  · rintro ⟨B, C⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    have hd : Disjoint B C := Finset.disjoint_of_subset_right h.2 Finset.disjoint_sdiff
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨U, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    simp only [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨B, C⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    have hd : Disjoint B C := Finset.disjoint_of_subset_right h.2 Finset.disjoint_sdiff
    simp only [Finset.union_sdiff_cancel_left hd]

/-- A symmetric sum is twice the sum over the sets without `u`. -/
lemma sum_powerset_symm' {R : Type*} [CommSemiring R] {U : Finset V} {u : V} (hu : u ∈ U)
    (φ : Finset V → R) (h : ∀ A ⊆ U, φ (U \ A) = φ A) :
    ∑ A ∈ U.powerset, φ A = 2 * ∑ A ∈ (U.erase u).powerset, φ A := by
  rw [sum_powerset_split hu, Finset.sum_add_distrib, two_mul]
  congr 1
  refine Finset.sum_nbij' (fun A => (U.erase u) \ A) (fun A => (U.erase u) \ A) ?_ ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro A _; exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA)
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA)
  · intro A hA
    rw [Finset.mem_powerset] at hA
    rw [← h (insert u A) (Finset.insert_subset hu (hA.trans (Finset.erase_subset _ _)))]
    congr 1
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto

/-- If the size of `U` is odd, then exactly one of the sets `A` and `U \ A` has even size. -/
lemma sum_powerset_half {M : Type*} [AddCommMonoid M] {U : Finset V} (hU : Odd #U)
    (φ : Finset V → M) :
    ∑ A ∈ U.powerset, φ A = ∑ A ∈ U.powerset, if Even #A then φ A + φ (U \ A) else 0 := by
  have hc : ∀ A ⊆ U, (Even #(U \ A) ↔ ¬ Even #A) := by
    intro A hA
    have h1 := Finset.card_sdiff_add_card_eq_card hA
    rw [Nat.even_iff, Nat.even_iff]
    rw [Nat.odd_iff] at hU
    omega
  rw [← Finset.sum_filter, Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not U.powerset (fun A => Even #A) φ]
  congr 1
  refine Finset.sum_nbij' (fun A => U \ A) (fun A => U \ A) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.sdiff_subset, (hc A hA.1).2 hA.2⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.sdiff_subset, fun h => (hc A hA.1).1 h hA.2⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rw [Finset.sdiff_sdiff_eq_self hA.1]

lemma sum_even {R : Type*} [CommRing R] {Z : Finset V} (hZ : Z.Nonempty) :
    ∑ B ∈ Z.powerset, (if Even #B then (1 : R) else 0) = 2 ^ (#Z - 1) := by
  obtain ⟨u, hu⟩ := hZ
  rw [sum_powerset_split hu]
  have h : ∀ A ∈ (Z.erase u).powerset, ((if Even #A then (1 : R) else 0) +
      (if Even #(insert u A) then 1 else 0)) = 1 := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    have h2 : u ∉ A := fun h => Finset.notMem_erase u Z (hA h)
    rw [Finset.card_insert_of_notMem h2]
    simp only [Nat.even_add_one]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl h]
  simp [Finset.card_erase_of_mem hu]

end Counting

/-! ### The four beginnings for a vertex `k` and a sink -/

section Four

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The paths that begin at `k`, without `k` (legs). -/
def PP {R : Type*} [CommSemiring R] (T : V → V → R) (k : V) (B : Finset V) : R := path T (T k) 1 B

/-- The free paths with at least one vertex. -/
def HH {R : Type*} [CommSemiring R] (T : V → V → R) (B : Finset V) : R :=
  path T (fun _ => 1) 0 B

/-- The ends of the four paths belong to different classes. -/
def D (a b c d : ZMod 4) : ZMod 4 :=
  if 2 + c ≠ a ∧ (1 + b ≠ a ∧ 1 + b ≠ 2 + c) ∧ (3 + d ≠ a ∧ 3 + d ≠ 2 + c ∧ 3 + d ≠ 1 + b)
  then 1 else 0

lemma four_eq_zero : (4 : ZMod 4) = 0 := by decide

lemma F_last (T : V → V → ZMod 4) (Z : Finset V) (E : Finset (ZMod 4)) (hE : #E = 1) :
    F T Z [(3, fun _ => 1, 0)] E = HH T Z * (if 3 + (#Z : ZMod 4) ∈ E then 1 else 0) := by
  rw [F_path T [] E _ Z rfl]
  rw [Finset.sum_eq_single_of_mem Z (Finset.mem_powerset_self Z)]
  · unfold HH
    congr 1
    split_ifs with h
    · have : E.erase (3 + (#Z : ZMod 4)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem h, hE]
      rw [this, F_nil four_eq_zero, Finset.sdiff_self]
      simp
    · rfl
  · intro B hB hBZ
    rw [Finset.mem_powerset] at hB
    split_ifs with h
    · have h1 : E.erase (3 + (#B : ZMod 4)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem h, hE]
      have h2 : Z \ B ≠ ∅ := by
        intro h3
        rw [Finset.sdiff_eq_empty_iff_subset] at h3
        exact hBZ (Finset.Subset.antisymm hB h3)
      rw [h1, F_nil four_eq_zero, ite_eq_right h2, mul_zero]
    · rw [mul_zero]

/-- The sum over the divisions into classes is a sum over four paths. -/
theorem F_four (T : V → V → ZMod 4) (Y : Finset V) (k : V) :
    F T Y [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ =
      ∑ U ∈ Y.powerset, ∑ A ∈ U.powerset, PP T k A * PP T k (U \ A) *
        ∑ B ∈ (Y \ U).powerset, HH T B * HH T ((Y \ U) \ B) *
          D (#A) (#B) (#(U \ A)) (#((Y \ U) \ B)) := by
  rw [F_path _ _ _ _ Y rfl]
  have h1 : ∀ B ∈ Y.powerset, path T (T k) 1 B *
      (if 0 + (#B : ZMod 4) ∈ (univ : Finset (ZMod 4)) then
        F T (Y \ B) [(2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)]
          (univ.erase (0 + (#B : ZMod 4))) else 0) =
      ∑ C ∈ (Y \ B).powerset, PP T k B * PP T k C *
        ∑ B' ∈ (Y \ (B ∪ C)).powerset, HH T B' * HH T ((Y \ (B ∪ C)) \ B') *
          D (#B) (#B') (#C) (#((Y \ (B ∪ C)) \ B')) := by
    intro B _
    rw [ite_eq_left (Finset.mem_univ _), F_path _ _ _ _ (Y \ B) rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← mul_assoc]
    change PP T k B * PP T k C * _ = _
    congr 1
    have h0 : (Y \ B) \ C = Y \ (B ∪ C) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [h0]
    set U' := Y \ (B ∪ C) with hU'
    split_ifs with h2
    · rw [F_path _ _ _ _ U' rfl]
      refine Finset.sum_congr rfl fun B' _ => ?_
      rw [mul_assoc]
      change HH T B' * _ = _
      congr 1
      have h2' := Finset.ne_of_mem_erase h2
      split_ifs with h3
      · have h4 := Finset.ne_of_mem_erase h3
        have h5 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h3)
        rw [F_last]
        · congr 1
          unfold D
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rw [zero_add] at h2' h5 ⊢
          congr 1
          apply propext
          constructor
          · rintro ⟨h6, h7, h8⟩; exact ⟨h2', ⟨h5, h4⟩, h8, h7, h6⟩
          · rintro ⟨_, _, h8, h7, h6⟩; exact ⟨h6, h7, h8⟩
        · rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      · unfold D
        rw [ite_eq_right, mul_zero]
        rintro ⟨_, ⟨h5, h4⟩, _⟩
        rw [zero_add] at h3
        exact h3 (Finset.mem_erase.2 ⟨h4, Finset.mem_erase.2 ⟨h5, Finset.mem_univ _⟩⟩)
    · symm
      refine Finset.sum_eq_zero fun B' _ => ?_
      unfold D
      rw [ite_eq_right, mul_zero]
      rintro ⟨h3, _⟩
      rw [zero_add] at h2
      exact h2 (Finset.mem_erase.2 ⟨h3, Finset.mem_univ _⟩)
  rw [Finset.sum_congr rfl h1, sum_chain Y (fun B C => PP T k B * PP T k C *
        ∑ B' ∈ (Y \ (B ∪ C)).powerset, HH T B' * HH T ((Y \ (B ∪ C)) \ B') *
          D (#B) (#B') (#C) (#((Y \ (B ∪ C)) \ B')))]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mem_powerset] at hA
  rw [Finset.union_sdiff_of_subset hA]

end Four

end TournamentParity
