import OddCrossing.Parity.Chains

/-! **The theorem of Rédei**, modulo two: the number of directed Hamiltonian paths of a tournament is odd. A spider consists of a vertex and two
disjoint directed paths that begin at this vertex. The number of the spiders on a set follows from the theorem of Rédei. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Sums

variable {V : Type*} [DecidableEq V]

lemma sum_powerset_split {M : Type*} [AddCommMonoid M] {U : Finset V} {u : V} (hu : u ∈ U)
    (φ : Finset V → M) :
    ∑ A ∈ U.powerset, φ A = ∑ A ∈ (U.erase u).powerset, (φ A + φ (insert u A)) := by
  conv_lhs => rw [← Finset.insert_erase hu]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase u U), Finset.sum_add_distrib]

/-- A sum over all subsets that is symmetric under the complement is even. -/
lemma sum_powerset_symm {R : Type*} [CommSemiring R] {U : Finset V} (hU : U.Nonempty)
    (φ : Finset V → R) (h : ∀ A ⊆ U, φ (U \ A) = φ A) :
    ∃ x, ∑ A ∈ U.powerset, φ A = 2 * x := by
  obtain ⟨u, hu⟩ := hU
  refine ⟨∑ A ∈ U.powerset with u ∈ A, φ A, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun A => u ∈ A) φ, two_mul]
  congr 1
  refine Finset.sum_nbij' (fun A => U \ A) (fun A => U \ A) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.2 ⟨hu, hA.2⟩⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.sdiff_subset, fun h' => (Finset.mem_sdiff.1 h').2 hA.2⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact (h A hA.1).symm

lemma two_eq_zero' : (2 : ZMod 2) = 0 := by decide

lemma add_self_zmod2 (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

end Sums

section Redei

variable {V : Type*} [DecidableEq V]

/-- The comparison of the first vertices of two paths. -/
lemma compare (T : V → V → ZMod 2) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T x y + T y x = 1) (A B : Finset V) (hA : A ⊆ W) (hB : B ⊆ W)
    (hd : Disjoint A B) (hne : ¬(A = ∅ ∧ B = ∅)) :
    path T (fun _ => 1) 1 A * path T (fun _ => 1) 1 B =
      ∑ a ∈ A, path T (T a) 1 (A.erase a) * path T (T a) 1 B +
      ∑ b ∈ B, path T (T b) 1 A * path T (T b) 1 (B.erase b) := by
  set P : V → Finset V → ZMod 2 := fun k => path T (T k) 1 with hP
  set hh : Finset V → ZMod 2 := fun A => ∑ a ∈ A, P a (A.erase a) with hhh
  have e1 : ∀ A, path T (fun _ => 1) 1 A = (if A = ∅ then 1 else 0) + hh A := by
    intro A
    rw [path_eq]
    simp only [one_mul, hhh, hP]
  have e2 : ∀ k B, P k B = (if B = ∅ then 1 else 0) + ∑ b ∈ B, T k b * P b (B.erase b) := by
    intro k B
    simp only [hP]
    rw [path_eq]
  have e3 : ∑ a ∈ A, P a (A.erase a) * P a B =
      (if B = ∅ then 1 else 0) * hh A + ∑ a ∈ A, ∑ b ∈ B, T a b * (P a (A.erase a) * P b (B.erase b)) := by
    simp only [hhh, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e2 a B, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  have e4 : ∑ b ∈ B, P b A * P b (B.erase b) =
      (if A = ∅ then 1 else 0) * hh B + ∑ a ∈ A, ∑ b ∈ B, T b a * (P a (A.erase a) * P b (B.erase b)) := by
    rw [Finset.sum_comm]
    simp only [hhh, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [e2 b A, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have e5 : ∑ a ∈ A, ∑ b ∈ B, T a b * (P a (A.erase a) * P b (B.erase b)) +
      ∑ a ∈ A, ∑ b ∈ B, T b a * (P a (A.erase a) * P b (B.erase b)) = hh A * hh B := by
    rw [← Finset.sum_add_distrib]
    simp only [hhh]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← add_mul, hT a (hA ha) b (hB hb) (fun h => Finset.disjoint_left.1 hd ha (h ▸ hb)), one_mul]
  change _ = ∑ a ∈ A, P a (A.erase a) * P a B + ∑ b ∈ B, P b A * P b (B.erase b)
  rw [e1 A, e1 B, e3, e4]
  have e6 : (if A = ∅ then (1 : ZMod 2) else 0) * (if B = ∅ then 1 else 0) = 0 := by
    by_cases h0 : A = ∅
    · rw [ite_eq_right (fun h' : B = ∅ => hne ⟨h0, h'⟩), mul_zero]
    · rw [ite_eq_right h0, zero_mul]
  linear_combination e6 - e5

/-- The comparison, summed over all divisions of a set into `A` and its complement with the weight `ω A`. -/
lemma compare_sum (T : V → V → ZMod 2) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T x y + T y x = 1) (S : Finset V) (hS : S ⊆ W)
    (hne : S.Nonempty) (ω : Finset V → ZMod 2) :
    ∑ A ∈ S.powerset, ω A * (path T (fun _ => 1) 1 A * path T (fun _ => 1) 1 (S \ A)) =
      ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset, (ω (insert k A) + ω A) *
        (path T (T k) 1 A * path T (T k) 1 ((S.erase k) \ A)) := by
  have h1 : ∀ A ∈ S.powerset, ω A * (path T (fun _ => 1) 1 A * path T (fun _ => 1) 1 (S \ A)) =
      ∑ a ∈ A, ω (insert a (A.erase a)) * (path T (T a) 1 (A.erase a) *
        path T (T a) 1 ((S.erase a) \ (A.erase a))) +
      ∑ b ∈ S \ A, ω A * (path T (T b) 1 A * path T (T b) 1 ((S.erase b) \ A)) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    rw [compare T W hT A (S \ A) (hA.trans hS) (Finset.sdiff_subset.trans hS)
      Finset.disjoint_sdiff, mul_add, Finset.mul_sum, Finset.mul_sum]
    · congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.insert_erase ha]
        congr 3
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨h5, h6⟩; exact ⟨⟨fun h7 => h6 (h7 ▸ ha), h5⟩, fun h7 => h6 h7.2⟩
        · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨h6, fun h8 => h7 ⟨h5, h8⟩⟩
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 3
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
    · rintro ⟨rfl, h⟩
      rw [Finset.sdiff_empty] at h
      exact hne.ne_empty h
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    sum_powerset_mem S (fun a A => ω (insert a A) * (path T (T a) 1 A *
        path T (T a) 1 ((S.erase a) \ A)))]
  have h2 : ∑ A ∈ S.powerset, ∑ b ∈ S \ A,
      ω A * (path T (T b) 1 A * path T (T b) 1 ((S.erase b) \ A)) =
      ∑ b ∈ S, ∑ A ∈ (S.erase b).powerset,
        ω A * (path T (T b) 1 A * path T (T b) 1 ((S.erase b) \ A)) := by
    refine Finset.sum_comm' ?_
    intro A b
    simp only [Finset.mem_powerset, Finset.mem_sdiff]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨fun v hv => Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hv), h3 hv⟩, h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h3.trans (Finset.erase_subset _ _), h4, fun h => Finset.notMem_erase b S (h3 h)⟩
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- **The theorem of Rédei** (modulo two, with the empty path): the number of directed Hamiltonian paths of a tournament is odd. -/
theorem redei (T : V → V → ZMod 2) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T x y + T y x = 1) :
    ∀ (n : ℕ) (S : Finset V), #S = n → S ⊆ W → path T (fun _ => 1) 1 S = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · simp
    · obtain ⟨s₀, hs₀⟩ := hne
      have key := compare_sum T W hT S hS ⟨s₀, hs₀⟩ (fun A => if s₀ ∈ A then 1 else 0)
      -- the left-hand side
      have h1 : ∑ A ∈ S.powerset, (if s₀ ∈ A then (1 : ZMod 2) else 0) *
          (path T (fun _ => 1) 1 A * path T (fun _ => 1) 1 (S \ A)) =
          ∑ A ∈ (S.erase s₀).powerset, (if A = S.erase s₀ then path T (fun _ => 1) 1 S else 1) := by
        rw [sum_powerset_split hs₀]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [Finset.mem_powerset] at hA
        have h2 : s₀ ∉ A := fun h => Finset.notMem_erase s₀ S (hA h)
        have h2' : A ⊆ S := hA.trans (Finset.erase_subset _ _)
        rw [ite_eq_right h2, zero_mul, zero_add, ite_eq_left (Finset.mem_insert_self _ _), one_mul]
        split_ifs with h3
        · subst h3
          rw [Finset.insert_erase hs₀]
          simp
        · have h4 : insert s₀ A ⊆ S := Finset.insert_subset hs₀ h2'
          have h5 : insert s₀ A ≠ S := by
            intro h
            apply h3
            rw [← h, Finset.erase_insert h2]
          have h6 : #(insert s₀ A) < n := by
            rw [← hn]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h4, h5⟩)
          have h7 : #(S \ insert s₀ A) < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
            intro h
            have := h ▸ hs₀
            rw [Finset.mem_sdiff] at this
            exact this.2 (Finset.mem_insert_self _ _)
          rw [ih _ h6 _ rfl (h4.trans hS), ih _ h7 _ rfl (Finset.sdiff_subset.trans hS), one_mul]
      -- the right-hand side
      have h2 : ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset,
          ((if s₀ ∈ insert k A then (1 : ZMod 2) else 0) + (if s₀ ∈ A then 1 else 0)) *
          (path T (T k) 1 A * path T (T k) 1 ((S.erase k) \ A)) =
          ∑ A ∈ (S.erase s₀).powerset,
            path T (T s₀) 1 A * path T (T s₀) 1 ((S.erase s₀) \ A) := by
        rw [Finset.sum_eq_single_of_mem s₀ hs₀]
        · refine Finset.sum_congr rfl fun A hA => ?_
          rw [Finset.mem_powerset] at hA
          have h3 : s₀ ∉ A := fun h => Finset.notMem_erase s₀ S (hA h)
          rw [ite_eq_right h3, ite_eq_left (Finset.mem_insert_self _ _), add_zero, one_mul]
        · intro k _ hk
          refine Finset.sum_eq_zero fun A _ => ?_
          have h3 : s₀ ∈ insert k A ↔ s₀ ∈ A := by
            rw [Finset.mem_insert]
            exact ⟨fun h => h.resolve_left fun h => hk h.symm, Or.inr⟩
          simp only [h3, add_self_zmod2, zero_mul]
      rw [h1, h2] at key
      have h3 : ∑ A ∈ (S.erase s₀).powerset,
          (if A = S.erase s₀ then path T (fun _ => 1) 1 S else 1) =
          path T (fun _ => 1) 1 S + 1 + 2 ^ #(S.erase s₀) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self (S.erase s₀)), ite_eq_left rfl]
        have h4 : ∑ A ∈ (S.erase s₀).powerset.erase (S.erase s₀),
            (if A = S.erase s₀ then path T (fun _ => 1) 1 S else (1 : ZMod 2)) =
            ∑ A ∈ (S.erase s₀).powerset.erase (S.erase s₀), 1 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hA)]
        have h5 : (1 : ZMod 2) + ∑ A ∈ (S.erase s₀).powerset.erase (S.erase s₀), 1 =
            2 ^ #(S.erase s₀) := by
          rw [Finset.add_sum_erase (S.erase s₀).powerset (fun _ => (1 : ZMod 2))
            (Finset.mem_powerset_self (S.erase s₀))]
          simp
        rw [h4, ← h5]
        linear_combination - (1 : ZMod 2) * two_eq_zero'
      rw [h3] at key
      rcases Finset.eq_empty_or_nonempty (S.erase s₀) with h0 | h0
      · rw [h0] at key
        simp at key
        linear_combination key + (-(1 : ZMod 2)) * two_eq_zero'
      · obtain ⟨x, hx⟩ := sum_powerset_symm h0
          (fun A => path T (T s₀) 1 A * path T (T s₀) 1 ((S.erase s₀) \ A)) (by
            intro A hA
            simp only [Finset.sdiff_sdiff_eq_self hA]
            ring)
        rw [hx, two_eq_zero', zero_pow h0.card_pos.ne', zero_mul] at key
        linear_combination key - two_eq_zero'

/-- The paths with at least one vertex. -/
theorem redei' (T : V → V → ZMod 2) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T x y + T y x = 1) (S : Finset V) (hS : S ⊆ W) :
    path T (fun _ => 1) 0 S = if S = ∅ then 0 else 1 := by
  have h := redei T W hT _ S rfl hS
  rw [path_eq] at h ⊢
  split_ifs with h0
  · subst h0; simp
  · rwa [ite_eq_right h0] at h

/-- **Spiders**: a vertex `k` with two legs, and the first leg has an even number of vertices. Modulo two their number on `S` is
`2 ^ (#S - 2)`. -/
theorem spiders (T : V → V → ZMod 2) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T x y + T y x = 1) (S : Finset V) (hS : S ⊆ W)
    (h2 : 2 ≤ #S) :
    ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset, (if Even #A then
      path T (T k) 1 A * path T (T k) 1 ((S.erase k) \ A) else 0) = 2 ^ (#S - 2) := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have key := compare_sum T W hT S hS hne (fun A => if #A % 4 = 1 ∨ #A % 4 = 2 then 1 else 0)
  have h3 : ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset, (if Even #A then
      path T (T k) 1 A * path T (T k) 1 ((S.erase k) \ A) else 0) =
      ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset,
        ((if #(insert k A) % 4 = 1 ∨ #(insert k A) % 4 = 2 then (1 : ZMod 2) else 0) +
          (if #A % 4 = 1 ∨ #A % 4 = 2 then 1 else 0)) *
        (path T (T k) 1 A * path T (T k) 1 ((S.erase k) \ A)) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    have hk : k ∉ A := fun h => Finset.notMem_erase k S (hA h)
    rw [Finset.card_insert_of_notMem hk]
    have h4 : (if (#A + 1) % 4 = 1 ∨ (#A + 1) % 4 = 2 then (1 : ZMod 2) else 0) +
        (if #A % 4 = 1 ∨ #A % 4 = 2 then 1 else 0) = if Even #A then 1 else 0 := by
      simp only [Nat.even_iff]
      have h5 : #A % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h6 : (#A + 1) % 4 = (#A % 4 + 1) % 4 := by omega
      have h7 : #A % 2 = (#A % 4) % 2 := by omega
      rw [h6, h7]
      interval_cases #A % 4 <;> decide
    rw [h4]
    split_ifs <;> simp
  rw [h3, ← key]
  have h4 : ∀ A ∈ S.powerset, (if #A % 4 = 1 ∨ #A % 4 = 2 then (1 : ZMod 2) else 0) *
      (path T (fun _ => 1) 1 A * path T (fun _ => 1) 1 (S \ A)) =
      if #A % 4 = 1 ∨ #A % 4 = 2 then (1 : ZMod 2) else 0 := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    rw [redei T W hT _ A rfl (hA.trans hS), redei T W hT _ (S \ A) rfl (Finset.sdiff_subset.trans hS)]
    simp
  rw [Finset.sum_congr rfl h4]
  obtain ⟨u, hu⟩ := hne
  rw [sum_powerset_split hu]
  have hc : #(S.erase u) = #S - 1 := Finset.card_erase_of_mem hu
  have hne' : (S.erase u).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w, hw⟩ := hne'
  rw [sum_powerset_split hw]
  have h5 : ∀ A ∈ ((S.erase u).erase w).powerset,
      ((if #A % 4 = 1 ∨ #A % 4 = 2 then (1 : ZMod 2) else 0) +
        (if #(insert u A) % 4 = 1 ∨ #(insert u A) % 4 = 2 then 1 else 0) +
      ((if #(insert w A) % 4 = 1 ∨ #(insert w A) % 4 = 2 then 1 else 0) +
        (if #(insert u (insert w A)) % 4 = 1 ∨ #(insert u (insert w A)) % 4 = 2 then 1 else 0))) =
      1 := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    have hwA : w ∉ A := fun h => Finset.notMem_erase w _ (hA h)
    have huA : u ∉ A := fun h => Finset.notMem_erase u S (Finset.mem_of_mem_erase (hA h))
    have huw : u ≠ w := fun h => Finset.notMem_erase u S (h ▸ hw)
    have huA' : u ∉ insert w A := by
      rw [Finset.mem_insert]; exact fun h => h.elim huw huA
    rw [Finset.card_insert_of_notMem huA', Finset.card_insert_of_notMem hwA,
      Finset.card_insert_of_notMem huA]
    have h5 : #A % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h6 : (#A + 1) % 4 = (#A % 4 + 1) % 4 := by omega
    have h7 : (#A + 1 + 1) % 4 = (#A % 4 + 2) % 4 := by omega
    rw [h6, h7]
    interval_cases #A % 4 <;> decide
  rw [Finset.sum_congr rfl h5, Finset.sum_const, Finset.card_powerset,
    Finset.card_erase_of_mem hw, hc, nsmul_eq_mul, mul_one]
  rw [show #S - 1 - 1 = #S - 2 by omega]
  push_cast
  rfl

end Redei

end TournamentParity
