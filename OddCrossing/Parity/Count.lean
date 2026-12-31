import OddCrossing.Parity.GoodCycle
import Mathlib.Data.Fintype.CardEmbedding

/-! **The numbers of the partitions.** The two theorems about the parity in the form of the paper: The number of the partitions with the property of
an even cycle is `8 * N`, and the number of the partitions for the rule Q with a fixed vertex `z` is `2 * N`, in both cases with an odd number `N`. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

/-! ### Partitions and functions -/

section Functions

variable {V : Type*} [DecidableEq V]

lemma cls_sub (Y : Finset V) (c : V → ZMod 4) (i : ZMod 4) : cls Y c i ⊆ Y := Finset.filter_subset _ _

lemma cls_disjoint (Y : Finset V) (c : V → ZMod 4) {i j : ZMod 4} (hij : i ≠ j) : Disjoint (cls Y c i) (cls Y c j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_cls] at h1 h2
  exact hij (h1.2.symm.trans h2.2)

lemma cls_card (Y : Finset V) (c : V → ZMod 4) :
    #(cls Y c 0) + #(cls Y c 1) + #(cls Y c 2) + #(cls Y c 3) = #Y := by
  rw [← Finset.length_toList Y, (toList_split Y c).length_eq]
  simp only [List.length_append, Finset.length_toList]
  ring

/-- A function that is zero outside of `Y` is determined by its classes in `Y`. -/
lemma cls_inj [Fintype V] {Y : Finset V} {c d : V → ZMod 4} (hc : c ∈ Cl Y) (hd : d ∈ Cl Y) (h : ∀ i, cls Y c i = cls Y d i) :
    c = d := by
  rw [mem_Cl] at hc hd
  funext v
  by_cases hv : v ∈ Y
  · have h1 : v ∈ cls Y c (c v) := mem_cls.2 ⟨hv, rfl⟩
    rw [h, mem_cls] at h1
    exact h1.2.symm
  · rw [hc v hv, hd v hv]

/-- Four disjoint classes that together have as many elements as `Y` and are contained in `Y` come from a function. -/
lemma exists_cls [Fintype V] {Y : Finset V} {X : ZMod 4 → Finset V} (hsub : ∀ i, X i ⊆ Y) (hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hcard : #Y ≤ #(X 0) + #(X 1) + #(X 2) + #(X 3)) : ∃ c ∈ Cl Y, ∀ i, cls Y c i = X i := by
  have hun : ∀ v ∈ Y, ∃ i, v ∈ X i := by
    have h1 : #(univ.biUnion X) = #(X 0) + #(X 1) + #(X 2) + #(X 3) := by
      rw [Finset.card_biUnion fun i _ j _ hij => hdis i j hij, univ4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have h2 : univ.biUnion X = Y :=
      Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 fun i _ => hsub i) (by rw [h1]; exact hcard)
    intro v hv
    rw [← h2, Finset.mem_biUnion] at hv
    obtain ⟨i, _, hi⟩ := hv
    exact ⟨i, hi⟩
  classical
  refine ⟨fun v => if h : v ∈ Y then (hun v h).choose else 0, ?_, ?_⟩
  · rw [mem_Cl]
    intro v hv
    exact dite_eq_right hv
  · intro i
    ext v
    rw [mem_cls]
    constructor
    · rintro ⟨hv, h⟩
      rw [dite_eq_left hv] at h
      rw [← h]
      exact (hun v hv).choose_spec
    · intro hv
      have hvY := hsub i hv
      refine ⟨hvY, ?_⟩
      rw [dite_eq_left hvY]
      by_contra hne
      exact Finset.disjoint_left.1 (hdis _ _ hne) (hun v hvY).choose_spec hv

end Functions

/-! ### The even cycle -/

section Even

open OddCrossing
open scoped Classical

variable {V : Type} [Fintype V]

/-- The number of the good functions with `z` in the class `0` is two modulo four, `s ≥ 2`. -/
lemma AA_eq_two (s : ℕ) (hs : 2 ≤ s) (hV : Fintype.card V = 4 * s) (L : V → V → Prop) (hL : IsTournament L) (z : V) :
    ∃ M : V → V → ZMod 2, (∀ X Y : Finset V, Disjoint X Y → pairValue L X Y = bv M X Y) ∧ AA M z (univ.erase z) = 2 := by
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
  have h2 := AA_two_sinks hM' hp hz hpW hsink s hs hW
  rw [hAA] at h2
  refine ⟨M, fun X Y hd => ?_, h2⟩
  rw [pairValue_eq L hL X Y hd]
  exact (bv_switch (mat L) a X Y).symm

/-- The four values in the cycle are one. -/
def Good (L : V → V → Prop) (c : V → ZMod 4) : Prop :=
  pairValue L (cls univ c 0) (cls univ c 1) = 1 ∧ pairValue L (cls univ c 1) (cls univ c 2) = 1 ∧
    pairValue L (cls univ c 2) (cls univ c 3) = 1 ∧ pairValue L (cls univ c 3) (cls univ c 0) = 1

lemma one_mul4 : ∀ a b c d : ZMod 2, a * b * c * d = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by decide

lemma one_ne_zero' {x : ZMod 2} (h : x = 1) : x ≠ 0 := by rw [h]; decide

lemma Good.sizes {L : V → V → Prop} {c : V → ZMod 4} (h : Good L c) {s : ℕ} (hV : Fintype.card V = 4 * s) (i : ZMod 4) :
    #(cls univ c i) = s := by
  have e1 := card_eq_of_pairValue (one_ne_zero' h.1)
  have e2 := card_eq_of_pairValue (one_ne_zero' h.2.1)
  have e3 := card_eq_of_pairValue (one_ne_zero' h.2.2.1)
  have e4 := cls_card univ c
  rw [Finset.card_univ, hV] at e4
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> omega

/-- The functions with `z` in the class `0`. -/
lemma card_good_zero (s : ℕ) (hs : 2 ≤ s) (hV : Fintype.card V = 4 * s) (L : V → V → Prop) (hL : IsTournament L) (z : V) :
    ((#{c : V → ZMod 4 | Good L c ∧ c z = 0} : ℕ) : ZMod 4) = 2 := by
  obtain ⟨M, hM, hAA⟩ := AA_eq_two s hs hV L hL z
  rw [← hAA]
  unfold AA li
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  rw [Finset.mem_filter, Finset.mem_filter, mem_Cl]
  have h0 : (∀ v, v ∉ univ.erase z → c v = 0) ↔ c z = 0 := by
    constructor
    · intro h; exact h z (Finset.notMem_erase z univ)
    · intro h v hv
      have : v = z := by
        by_contra hne
        exact hv (Finset.mem_erase.2 ⟨hne, Finset.mem_univ v⟩)
      rw [this, h]
  rw [h0]
  have key : c z = 0 → (tc M z (univ.erase z) c = 1 ↔ Good L c) := by
    intro hcz
    have c0 : insert z (cls (univ.erase z) c 0) = cls univ c 0 := by
      ext v
      rw [Finset.mem_insert, mem_cls, mem_cls, Finset.mem_erase]
      constructor
      · rintro (rfl | h)
        · exact ⟨Finset.mem_univ _, hcz⟩
        · exact ⟨Finset.mem_univ _, h.2⟩
      · rintro ⟨_, h⟩
        by_cases hv : v = z
        · exact Or.inl hv
        · exact Or.inr ⟨⟨hv, Finset.mem_univ _⟩, h⟩
    have ci : ∀ i, i ≠ 0 → cls (univ.erase z) c i = cls univ c i := by
      intro i hi
      ext v
      rw [mem_cls, mem_cls, Finset.mem_erase]
      constructor
      · rintro ⟨_, h⟩; exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨_, h⟩
        refine ⟨⟨fun hv => hi ?_, Finset.mem_univ _⟩, h⟩
        rw [← h, hv, hcz]
    unfold tc gk Good
    rw [c0, ci 1 (by decide), ci 2 (by decide), ci 3 (by decide), one_mul4, hM _ _ (cls_disjoint _ _ (by decide)),
      hM _ _ (cls_disjoint _ _ (by decide)), hM _ _ (cls_disjoint _ _ (by decide)), hM _ _ (cls_disjoint _ _ (by decide))]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, (key h2).2 h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨Finset.mem_univ _, (key h2).1 h1, h2⟩

/-- A rotation of the four classes. -/
lemma good_shift (L : V → V → Prop) (c : V → ZMod 4) : Good L (fun v => c v + 1) ↔ Good L c := by
  have h : ∀ i, cls univ (fun v => c v + 1) i = cls univ c (i - 1) := by
    intro i
    ext v
    rw [mem_cls, mem_cls]
    exact and_congr_right fun _ => ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  unfold Good
  rw [h, h, h, h, show (0 : ZMod 4) - 1 = 3 by decide, show (1 : ZMod 4) - 1 = 0 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
    show (3 : ZMod 4) - 1 = 2 by decide]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, c, d, a⟩, fun ⟨a, b, c, d⟩ => ⟨d, a, b, c⟩⟩

/-- All good functions: four times the number with `z` in the class `0`. -/
lemma card_good_eq (L : V → V → Prop) (z : V) :
    #{c : V → ZMod 4 | Good L c} = 4 * #{c : V → ZMod 4 | Good L c ∧ c z = 0} := by
  have h1 : ∀ a : ZMod 4, #{c : V → ZMod 4 | Good L c ∧ c z = a + 1} = #{c : V → ZMod 4 | Good L c ∧ c z = a} := by
    intro a
    refine (Finset.card_nbij' (fun c v => c v + 1) (fun c v => c v - 1) ?_ ?_ ?_ ?_).symm
    · intro c hc
      rw [Finset.coe_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, (good_shift L c).2 hc.2.1, by change c z + 1 = a + 1; rw [hc.2.2]⟩
    · intro c hc
      rw [Finset.coe_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, (good_shift L _).1 ?_, by change c z - 1 = a; rw [hc.2.2]; ring⟩
      simpa using hc.2.1
    · intro c _; funext v; simp
    · intro c _; funext v; simp
  have h2 := Finset.card_eq_sum_card_fiberwise (s := ({c : V → ZMod 4 | Good L c} : Finset (V → ZMod 4))) (t := univ)
    (f := fun c => c z) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [h2, univ4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.filter_filter]
  have e0 := h1 0
  have e1 := h1 1
  have e2 := h1 2
  rw [show (0 : ZMod 4) + 1 = 1 by decide] at e0
  rw [show (1 : ZMod 4) + 1 = 2 by decide] at e1
  rw [show (2 : ZMod 4) + 1 = 3 by decide] at e2
  omega

/-- The number of all good functions is `8 * N` with an odd number `N`. -/
lemma card_good (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 4 * s) (L : V → V → Prop) (hL : IsTournament L) :
    ∃ N : ℕ, Odd N ∧ #{c : V → ZMod 4 | Good L c} = 8 * N := by
  rcases Nat.lt_or_ge 1 s with hs2 | hs1
  · obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have h1 := card_good_zero s hs2 hV L hL z
    have h2 : #{c : V → ZMod 4 | Good L c ∧ c z = 0} % 4 = 2 := by
      have h3 := (ZMod.natCast_eq_natCast_iff _ 2 4).1 (by rw [h1]; rfl)
      exact h3
    refine ⟨2 * (#{c : V → ZMod 4 | Good L c ∧ c z = 0} / 4) + 1, ⟨_, rfl⟩, ?_⟩
    rw [card_good_eq L z]
    omega
  · -- four vertices: all partitions into classes with one element
    have hs' : s = 1 := by omega
    subst hs'
    refine ⟨3, by decide, ?_⟩
    have h1 : (univ : Finset (V → ZMod 4)).filter (Good L) = univ.filter Function.Injective := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ⟨fun h x y hxy => ?_, fun h => ?_⟩
      · have h2 := Finset.card_le_one.1 (h.sizes hV (c x)).le
        exact h2 x (mem_cls.2 ⟨Finset.mem_univ _, rfl⟩) y (mem_cls.2 ⟨Finset.mem_univ _, hxy.symm⟩)
      · have hb : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).2 ⟨h, by rw [hV, ZMod.card]⟩
        have h3 : ∀ i, ∃ v, cls univ c i = {v} ∧ c v = i := by
          intro i
          obtain ⟨v, hv⟩ := hb.2 i
          refine ⟨v, ?_, hv⟩
          ext w
          rw [mem_cls, Finset.mem_singleton]
          exact ⟨fun h4 => h (h4.2.trans hv.symm), fun h4 => ⟨Finset.mem_univ _, by rw [h4, hv]⟩⟩
        obtain ⟨v0, e0, f0⟩ := h3 0
        obtain ⟨v1, e1, f1⟩ := h3 1
        obtain ⟨v2, e2, f2⟩ := h3 2
        obtain ⟨v3, e3, f3⟩ := h3 3
        have hne : ∀ {v w : V} {i j : ZMod 4}, c v = i → c w = j → i ≠ j → v ≠ w := by
          rintro v w i j rfl rfl hij rfl; exact hij rfl
        unfold Good
        rw [e0, e1, e2, e3]
        exact ⟨pairValue_singleton L hL (hne f0 f1 (by decide)), pairValue_singleton L hL (hne f1 f2 (by decide)),
          pairValue_singleton L hL (hne f2 f3 (by decide)), pairValue_singleton L hL (hne f3 f0 (by decide))⟩
    rw [h1, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (ZMod 4)), Fintype.card_embedding_eq,
      hV, ZMod.card]
    rfl

/-- **The number of the partitions with the property of an even cycle** (Schulze): in a tournament with `4 * s` vertices, `s ≥ 1`, the number of the
partitions `(X 0, X 1, X 2, X 3)` into classes with `s` vertices for which all four values are one is `8 * N` with an odd number `N`. -/
theorem card_goodCycle (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 4 * s) (L : V → V → Prop) (hL : IsTournament L) :
    ∃ N : ℕ, Odd N ∧ {X : Fin 4 → Finset V | FourClasses s (X 0) (X 1) (X 2) (X 3) ∧
      pairValue L (X 0) (X 1) = 1 ∧ pairValue L (X 1) (X 2) = 1 ∧ pairValue L (X 2) (X 3) = 1 ∧
      pairValue L (X 3) (X 0) = 1}.ncard = 8 * N := by
  obtain ⟨N, hN, h⟩ := card_good s hs hV L hL
  refine ⟨N, hN, ?_⟩
  rw [← h, ← Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun (c : V → ZMod 4) (i : Fin 4) => cls univ c i) (({c : V → ZMod 4 | Good L c} : Finset (V → ZMod 4)) : Set (V → ZMod 4)) := by
    intro c _ d _ hcd
    refine cls_inj (Y := univ) (mem_Cl.2 fun v hv => absurd (Finset.mem_univ v) hv) (mem_Cl.2 fun v hv => absurd (Finset.mem_univ v) hv) ?_
    intro i
    exact congrFun hcd i
  rw [← hinj.ncard_image]
  congr 1
  ext X
  rw [Set.mem_image]
  constructor
  · rintro ⟨⟨s0, s1, s2, s3, d01, d02, d03, d12, d13, d23⟩, h1, h2, h3, h4⟩
    have hdis : ∀ i j : ZMod 4, i ≠ j → Disjoint (X i) (X j) := by
      intro i j hij
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hij
          | assumption
          | (apply Disjoint.symm; assumption)
    obtain ⟨c, _, hc⟩ := exists_cls (Y := univ) (X := X) (fun i => Finset.subset_univ _) hdis
      (by rw [Finset.card_univ, hV]; change 4 * s ≤ #(X 0) + #(X 1) + #(X 2) + #(X 3); omega)
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold Good
      rw [hc, hc, hc, hc]
      exact ⟨h1, h2, h3, h4⟩
    · funext i; exact hc i
  · rintro ⟨c, hc, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    have hg := hc.2
    have n01 : (0 : ZMod 4) ≠ 1 := by decide
    have n02 : (0 : ZMod 4) ≠ 2 := by decide
    have n03 : (0 : ZMod 4) ≠ 3 := by decide
    have n12 : (1 : ZMod 4) ≠ 2 := by decide
    have n13 : (1 : ZMod 4) ≠ 3 := by decide
    have n23 : (2 : ZMod 4) ≠ 3 := by decide
    exact ⟨⟨hg.sizes hV 0, hg.sizes hV 1, hg.sizes hV 2, hg.sizes hV 3, cls_disjoint univ c n01, cls_disjoint univ c n02,
      cls_disjoint univ c n03, cls_disjoint univ c n12, cls_disjoint univ c n13, cls_disjoint univ c n23⟩, hg⟩

end Even

/-! ### The rule Q -/

section Odd

open OddCrossing
open scoped Classical

variable {V : Type} [Fintype V]

set_option maxHeartbeats 800000 in
/-- For a fixed vertex `k` the sum over all divisions of the other vertices is the number of the functions for which the four values are one, modulo
four. -/
lemma F_eq_count (L : V → V → Prop) (hL : IsTournament L) (z : V) :
    ∃ T : V → V → ZMod 4, (∀ x ∈ univ.erase z, ∀ y ∈ univ.erase z, x ≠ y → red (T x y) + red (T y x) = 1) ∧
      ∀ k ∈ univ.erase z, ((univ.erase z).erase k).Nonempty →
        F T ((univ.erase z).erase k) [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ =
          ((#{c ∈ Cl ((univ.erase z).erase k) | tt L (cls ((univ.erase z).erase k) c 0) (cls ((univ.erase z).erase k) c 1)
            (cls ((univ.erase z).erase k) c 2) (cls ((univ.erase z).erase k) c 3) k z = 1} : ℕ) : ZMod 4) := by
  set W : Finset V := univ.erase z with hWdef
  set a : V → ZMod 2 := fun u => if u = z then 0 else 1 + mat L u z with ha
  set Ts : V → V → ZMod 2 := fun x y => mat L x y + a x + a y with hTs
  have hsink : ∀ x, x ≠ z → Ts x z = 1 := by
    intro x hx
    simp only [hTs, ha, ite_eq_right hx, ite_true, add_zero]
    have := CharTwo.add_self_eq_zero (mat L x z)
    linear_combination this
  set T : V → V → ZMod 4 := fun x y => if Ts x y = 1 then 1 else 0 with hTdef
  have hred : ∀ x y, red (T x y) = Ts x y := fun x y => red_lift (Ts x y)
  refine ⟨T, ?_, ?_⟩
  · intro x _ y _ hxy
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
  · intro k hk hYne
    have hkz : k ≠ z := Finset.ne_of_mem_erase hk
    set Y := W.erase k with hY
    have hkY : k ∉ Y := Finset.notMem_erase k W
    have hzY : z ∉ Y := fun h => Finset.notMem_erase z univ (Finset.mem_of_mem_erase h)
    obtain ⟨y₀, hy₀⟩ := hYne
    have hdis : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j → Disjoint (cls Y c i) (cls Y c j) := fun c i j hij => cls_disjoint Y c hij
    have hb1 : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
        red (bl T (T k) 1 (cls Y c i) (cls Y c j)) = pairValue L (insert k (cls Y c i)) (insert z (cls Y c j)) := by
      intro c i j hij
      have hkX : k ∉ cls Y c i := fun h => hkY (cls_sub Y c i h)
      have hzX : z ∉ cls Y c j := fun h => hzY (cls_sub Y c j h)
      have hd : Disjoint (insert k (cls Y c i)) (insert z (cls Y c j)) := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, fun h => hzY (cls_sub Y c i h), hdis c i j hij⟩
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hkz h
        · exact hkY (cls_sub Y c j h)
      rw [pairValue_eq L hL _ _ hd, ← bv_switch (mat L) a, ← per_sink Ts k z (cls Y c i) (cls Y c j) hkX hzX]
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
        · exact hsink x fun h => hzY (h ▸ cls_sub Y c i hx)
    have hb2 : ∀ (c : V → ZMod 4) (i j : ZMod 4), i ≠ j →
        red (bl T (fun _ => 1) 0 (cls Y c i) (cls Y c j)) = pairValue L (cls Y c i) (cls Y c j) := by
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
        bl T (fun _ => 1) 0 (cls Y c 1) (cls Y c 2) * bl T (fun _ => 1) 0 (cls Y c 3) (cls Y c 0) with hn
    have hFn : F T Y [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ = ∑ c ∈ Cl Y, n c := by
      unfold F
      exact Finset.sum_congr rfl fun c _ => summand_eq T Y c (T k) (fun _ => 1) 1 0
    have hrn : ∀ c, red (n c) = tt L (cls Y c 0) (cls Y c 1) (cls Y c 2) (cls Y c 3) k z := by
      intro c
      simp only [hn, map_mul]
      rw [hb1 c 0 1 (by decide), hb1 c 2 3 (by decide), hb2 c 1 2 (by decide), hb2 c 3 0 (by decide)]
      unfold tt
      rw [pairValue_comm L (cls Y c 1) (cls Y c 2), pairValue_comm L (cls Y c 3) (cls Y c 0)]
      ring
    -- a rotation by two classes does not change the summand
    have hsh : ∀ c, n (fun v => if v ∈ Y then c v + 2 else 0) = n c := by
      intro c
      have h : ∀ i, cls Y (fun v => if v ∈ Y then c v + 2 else 0) i = cls Y c (i + 2) := cls_shift Y c
      have a1 : (0 : ZMod 4) + 2 = 2 := by decide
      have a2 : (1 : ZMod 4) + 2 = 3 := by decide
      have a3 : (2 : ZMod 4) + 2 = 0 := by decide
      have a4 : (3 : ZMod 4) + 2 = 1 := by decide
      simp only [hn, h, a1, a2, a3, a4]
      ring
    have h0 : ∀ c, red (n c - li (red (n c))) = 0 := by
      intro c
      rw [map_sub, red_li, sub_self]
    have hsum : ∑ c ∈ Cl Y, (n c - li (red (n c))) = 0 := by
      refine sum_symm4 Y y₀ hy₀ (fun c => n c - li (red (n c))) ?_ ?_ ?_ ?_ ?_
      · intro c _
        rw [hsh c]
      · intro c _
        rw [h0, h0, add_zero]
      · intro c _ h
        exact absurd (h0 c) h
      · intro c _
        rw [h0, h0, add_zero]
      · intro c _ h
        exact absurd (h0 c) h
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum
    rw [hFn, hsum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hrn]
    rfl

/-- **The number of the partitions for the rule Q**: in a tournament with `4 * s + 2` vertices, `s ≥ 1`, and for a fixed vertex `z`, the number of the
partitions `(X 0, X 1, X 2, X 3, {k})` of the set of all other vertices into four classes with `s` vertices and one more vertex `k` for which the four
values are one is `2 * N` with an odd number `N`. -/
theorem card_ruleQ (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 4 * s + 2) (L : V → V → Prop) (hL : IsTournament L) (z : V) :
    ∃ N : ℕ, Odd N ∧ {p : (Fin 4 → Finset V) × V | FourClasses s (p.1 0) (p.1 1) (p.1 2) (p.1 3) ∧ p.2 ≠ z ∧
      (∀ i, p.2 ∉ p.1 i ∧ z ∉ p.1 i) ∧ pairValue L (insert p.2 (p.1 0)) (insert z (p.1 1)) = 1 ∧ pairValue L (p.1 1) (p.1 2) = 1 ∧
      pairValue L (insert p.2 (p.1 2)) (insert z (p.1 3)) = 1 ∧ pairValue L (p.1 3) (p.1 0) = 1}.ncard = 2 * N := by
  obtain ⟨T, hT, hF⟩ := F_eq_count L hL z
  have hW : #(univ.erase z) = 4 * s + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV]; rfl
  have hYc : ∀ k ∈ univ.erase z, #((univ.erase z).erase k) = 4 * s := by
    intro k hk
    rw [Finset.card_erase_of_mem hk, hW]; rfl
  set A : V → Finset (V → ZMod 4) := fun k => {c ∈ Cl ((univ.erase z).erase k) | tt L (cls ((univ.erase z).erase k) c 0)
    (cls ((univ.erase z).erase k) c 1) (cls ((univ.erase z).erase k) c 2) (cls ((univ.erase z).erase k) c 3) k z = 1} with hA
  have h1 : ((∑ k ∈ univ.erase z, #(A k) : ℕ) : ZMod 4) = 2 := by
    rw [← total T (univ.erase z) hT s hs hW]
    push_cast
    refine Finset.sum_congr rfl fun k hk => (hF k hk (Finset.card_pos.1 ?_)).symm
    rw [hYc k hk]; omega
  have h2 : (∑ k ∈ univ.erase z, #(A k)) % 4 = 2 := (ZMod.natCast_eq_natCast_iff _ 2 4).1 (by rw [h1]; rfl)
  refine ⟨2 * ((∑ k ∈ univ.erase z, #(A k)) / 4) + 1, ⟨_, rfl⟩, ?_⟩
  have h3 : 2 * (2 * ((∑ k ∈ univ.erase z, #(A k)) / 4) + 1) = ∑ k ∈ univ.erase z, #(A k) := by omega
  rw [h3, ← Finset.card_sigma, ← Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun x : (_ : V) × (V → ZMod 4) => ((fun i : Fin 4 => cls ((univ.erase z).erase x.1) x.2 i, x.1) : (Fin 4 → Finset V) × V))
      (((univ.erase z).sigma A : Finset ((_ : V) × (V → ZMod 4))) : Set ((_ : V) × (V → ZMod 4))) := by
    rintro ⟨k, c⟩ hc ⟨k', d⟩ hd hcd
    rw [Finset.mem_coe, Finset.mem_sigma] at hc hd
    obtain ⟨e1, e2⟩ := Prod.mk.inj hcd
    change k = k' at e2
    subst e2
    have e3 : c = d := cls_inj (Finset.mem_filter.1 hc.2).1 (Finset.mem_filter.1 hd.2).1 fun i => congrFun e1 i
    rw [e3]
  rw [← hinj.ncard_image]
  congr 1
  ext ⟨X, k⟩
  rw [Set.mem_image]
  have n01 : (0 : ZMod 4) ≠ 1 := by decide
  have n02 : (0 : ZMod 4) ≠ 2 := by decide
  have n03 : (0 : ZMod 4) ≠ 3 := by decide
  have n12 : (1 : ZMod 4) ≠ 2 := by decide
  have n13 : (1 : ZMod 4) ≠ 3 := by decide
  have n23 : (2 : ZMod 4) ≠ 3 := by decide
  constructor
  · rintro ⟨⟨s0, s1, s2, s3, d01, d02, d03, d12, d13, d23⟩, hkz, hout, p1, p2, p3, p4⟩
    change #(X 0) = s at s0
    change #(X 1) = s at s1
    change #(X 2) = s at s2
    change #(X 3) = s at s3
    change k ≠ z at hkz
    have hk : k ∈ univ.erase z := Finset.mem_erase.2 ⟨hkz, Finset.mem_univ _⟩
    have hdis : ∀ i j : ZMod 4, i ≠ j → Disjoint (X i) (X j) := by
      intro i j hij
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hij
          | assumption
          | (apply Disjoint.symm; assumption)
    obtain ⟨c, hcl, hc⟩ := exists_cls (Y := (univ.erase z).erase k) (X := X)
      (fun i v hv => Finset.mem_erase.2 ⟨fun h => (hout i).1 (h ▸ hv), Finset.mem_erase.2 ⟨fun h => (hout i).2 (h ▸ hv), Finset.mem_univ _⟩⟩)
      hdis (by rw [hYc k hk]; change 4 * s ≤ #(X 0) + #(X 1) + #(X 2) + #(X 3); omega)
    refine ⟨⟨k, c⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨hk, Finset.mem_filter.2 ⟨hcl, ?_⟩⟩
      unfold tt
      rw [hc, hc, hc, hc, one_mul4]
      exact ⟨p1, p3, (pairValue_comm L _ _).trans p4, (pairValue_comm L _ _).trans p2⟩
    · exact Prod.ext (funext fun i => hc i) rfl
  · rintro ⟨⟨k', c⟩, hc, he⟩
    obtain ⟨rfl, e2⟩ := Prod.mk.inj he
    change k' = k at e2
    subst e2
    rw [Finset.mem_coe, Finset.mem_sigma] at hc
    obtain ⟨hk, hc⟩ := hc
    change k' ∈ univ.erase z at hk
    have ht : tt L (cls ((univ.erase z).erase k') c 0) (cls ((univ.erase z).erase k') c 1) (cls ((univ.erase z).erase k') c 2)
        (cls ((univ.erase z).erase k') c 3) k' z = 1 := (Finset.mem_filter.1 hc).2
    have hkz : k' ≠ z := Finset.ne_of_mem_erase hk
    have hko : ∀ i, k' ∉ cls ((univ.erase z).erase k') c i := fun i h => Finset.notMem_erase k' _ (cls_sub _ c i h)
    have hzo : ∀ i, z ∉ cls ((univ.erase z).erase k') c i := fun i h => Finset.notMem_erase z univ (Finset.mem_of_mem_erase (cls_sub _ c i h))
    obtain ⟨g1, g2, g3⟩ := sizes_of_tt (hko 0) (hzo 1) (one_ne_zero' ht)
    have g4 := cls_card ((univ.erase z).erase k') c
    rw [hYc k' hk] at g4
    unfold tt at ht
    rw [one_mul4] at ht
    obtain ⟨p1, p3, p4, p2⟩ := ht
    refine ⟨⟨?_, ?_, ?_, ?_, cls_disjoint _ c n01, cls_disjoint _ c n02, cls_disjoint _ c n03, cls_disjoint _ c n12, cls_disjoint _ c n13,
      cls_disjoint _ c n23⟩, hkz, fun i => ⟨hko i, hzo i⟩, p1, (pairValue_comm L _ _).trans p2, p3, (pairValue_comm L _ _).trans p4⟩
    · change #(cls ((univ.erase z).erase k') c 0) = s; omega
    · change #(cls ((univ.erase z).erase k') c 1) = s; omega
    · change #(cls ((univ.erase z).erase k') c 2) = s; omega
    · change #(cls ((univ.erase z).erase k') c 3) = s; omega

end Odd

end TournamentParity
