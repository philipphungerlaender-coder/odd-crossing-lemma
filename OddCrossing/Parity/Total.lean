import OddCrossing.Parity.Counting

/-! **The count modulo four.** The sum over all vertices `k` and all divisions of the other vertices into four classes is two modulo four, if the
number of vertices without the sink is one modulo four. -/

set_option linter.unusedSectionVars false

namespace TournamentParity

open Finset

section Total

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma D_odd : ∀ a b c d : ZMod 4, a + b + c + d = 0 → (a + c = 1 ∨ a + c = 3) →
    D a b c d + D a d c b + (D c b a d + D c d a b) = 2 := by decide

lemma D_even : ∀ a b c d : ZMod 4, a + b + c + d = 0 → (a + c = 0 ∨ a + c = 2) →
    D a b c d = (if a = c then 1 else 0) * (if b = d then 1 else 0) := by decide

/-- The reduction modulo two. -/
abbrev red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

lemma two_mul_eq : ∀ x y : ZMod 4, red x = red y → 2 * x = 2 * y := by decide

omit [Fintype V] in
lemma map_pw {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (T : V → V → R) :
    ∀ (n : ℕ) (ρ : V → R) (κ : R) (B : Finset V),
    φ (pw T n ρ κ B) = pw (fun x y => φ (T x y)) n (fun y => φ (ρ y)) (φ κ) B := by
  intro n
  induction n with
  | zero => intro ρ κ B; simp only [pw]; split_ifs <;> simp
  | succ n ih =>
    intro ρ κ B
    simp only [pw, map_sum, map_mul, ih, map_one]

omit [Fintype V] in
lemma map_path {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (T : V → V → R)
    (ρ : V → R) (κ : R) (B : Finset V) :
    φ (path T ρ κ B) = path (fun x y => φ (T x y)) (fun y => φ (ρ y)) (φ κ) B := map_pw φ T _ ρ κ B

omit [Fintype V] in
lemma red_PP (T : V → V → ZMod 4) (k : V) (B : Finset V) :
    red (PP T k B) = path (fun x y => red (T x y)) (fun y => red (T k y)) 1 B := by
  unfold PP; rw [map_path, map_one]

omit [Fintype V] in
lemma red_HH (T : V → V → ZMod 4) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → red (T x y) + red (T y x) = 1) (B : Finset V) (hB : B ⊆ W) :
    red (HH T B) = if B = ∅ then 0 else 1 := by
  unfold HH
  rw [map_path, map_one, map_zero]
  exact redei' (fun x y => red (T x y)) W hT B hB

/-- The unordered pairs of legs (the leg of even size is the first one). -/
def hP (T : V → V → ZMod 4) (k : V) (U : Finset V) : ZMod 4 :=
  ∑ A ∈ U.powerset, if Even #A then PP T k A * PP T k (U \ A) else 0

/-- The unordered pairs of free paths (the path of even size is the first one). -/
def hH (T : V → V → ZMod 4) (Z : Finset V) : ZMod 4 :=
  ∑ B ∈ Z.powerset, if Even #B then HH T B * HH T (Z \ B) else 0

/-- The contribution of the divisions for which the two legs together cover `U`. -/
def N (T : V → V → ZMod 4) (Y : Finset V) (k : V) (U : Finset V) : ZMod 4 :=
  ∑ A ∈ U.powerset, PP T k A * PP T k (U \ A) *
    ∑ B ∈ (Y \ U).powerset, HH T B * HH T ((Y \ U) \ B) *
      D (#A) (#B) (#(U \ A)) (#((Y \ U) \ B))

omit [Fintype V] in
lemma card_cast {A U : Finset V} (h : A ⊆ U) : (#A : ZMod 4) + (#(U \ A) : ZMod 4) = (#U : ZMod 4) := by
  have := Finset.card_sdiff_add_card_eq_card h
  rw [← this]; push_cast; ring

omit [Fintype V] in
lemma cast_odd {n : ℕ} (h : Odd n) : (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  rw [Nat.odd_iff] at h
  have h1 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h1 with h1 | h1
  · left
    have := (ZMod.natCast_eq_natCast_iff' n 1 4).2 (by rw [h1])
    simpa using this
  · right
    have := (ZMod.natCast_eq_natCast_iff' n 3 4).2 (by rw [h1])
    simpa using this

omit [Fintype V] in
lemma cast_even {n : ℕ} (h : Even n) : (n : ZMod 4) = 0 ∨ (n : ZMod 4) = 2 := by
  rw [Nat.even_iff] at h
  have h1 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h1 with h1 | h1
  · left
    have := (ZMod.natCast_eq_natCast_iff' n 0 4).2 (by rw [h1])
    simpa using this
  · right
    have := (ZMod.natCast_eq_natCast_iff' n 2 4).2 (by rw [h1])
    simpa using this

omit [Fintype V] in
lemma N_odd (T : V → V → ZMod 4) (Y : Finset V) (hY : #Y % 4 = 0) (k : V) (U : Finset V)
    (hU : U ⊆ Y) (ho : Odd #U) : N T Y k U = 2 * (hP T k U * hH T (Y \ U)) := by
  set Z := Y \ U with hZ
  have hc : #Z + #U = #Y := Finset.card_sdiff_add_card_eq_card hU
  have hoZ : Odd #Z := by rw [Nat.odd_iff] at ho ⊢; omega
  have hsum : (#U : ZMod 4) + (#Z : ZMod 4) = 0 := by
    have h1 : ((#U + #Z : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 4).2 (by omega)
    simpa using h1
  unfold N hP
  rw [← hZ, sum_powerset_half ho, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mem_powerset] at hA
  split_ifs with hAe
  · rw [Finset.sdiff_sdiff_eq_self hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      sum_powerset_half hoZ]
    unfold hH
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_powerset] at hB
    split_ifs with hBe
    · rw [Finset.sdiff_sdiff_eq_self hB]
      have h1 := card_cast hA
      have h2 := card_cast hB
      have h3 := D_odd (#A) (#B) (#(U \ A)) (#(Z \ B))
        (by rw [← hsum, ← h1, ← h2]; ring) (by rw [h1]; exact cast_odd ho)
      linear_combination (PP T k A * PP T k (U \ A) * (HH T B * HH T (Z \ B))) * h3
    · simp
  · simp

omit [Fintype V] in
lemma N_even (T : V → V → ZMod 4) (Y : Finset V) (hY : #Y % 4 = 0) (k : V) (U : Finset V)
    (hU : U ⊆ Y) (he : Even #U) (hne : U.Nonempty) : N T Y k U = 0 := by
  set Z := Y \ U with hZ
  have hc : #Z + #U = #Y := Finset.card_sdiff_add_card_eq_card hU
  have hsum : (#U : ZMod 4) + (#Z : ZMod 4) = 0 := by
    have h1 : ((#U + #Z : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 4).2 (by omega)
    simpa using h1
  have h0 : N T Y k U = (∑ A ∈ U.powerset, PP T k A * PP T k (U \ A) *
        (if (#A : ZMod 4) = (#(U \ A) : ZMod 4) then 1 else 0)) *
      ∑ B ∈ Z.powerset, HH T B * HH T (Z \ B) *
        (if (#B : ZMod 4) = (#(Z \ B) : ZMod 4) then 1 else 0) := by
    unfold N
    rw [← hZ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    rw [mul_assoc, mul_assoc (PP T k A * PP T k (U \ A))] 
    rw [← mul_assoc, ← mul_assoc] 
    rw [mul_assoc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_powerset] at hB
    have h1 := card_cast hA
    have h2 := card_cast hB
    rw [D_even (#A) (#B) (#(U \ A)) (#(Z \ B))
      (by rw [← hsum, ← h1, ← h2]; ring) (by rw [h1]; exact cast_even he)]
    ring
  obtain ⟨u, hu⟩ := hne
  rw [h0, sum_powerset_symm' hu]
  · rcases Finset.eq_empty_or_nonempty Z with hZ0 | ⟨z, hz⟩
    · rw [hZ0]
      simp [HH]
    · rw [sum_powerset_symm' hz]
      · linear_combination (∑ A ∈ (U.erase u).powerset, PP T k A * PP T k (U \ A) *
          (if (#A : ZMod 4) = (#(U \ A) : ZMod 4) then 1 else 0)) *
          (∑ B ∈ (Z.erase z).powerset, HH T B * HH T (Z \ B) *
            (if (#B : ZMod 4) = (#(Z \ B) : ZMod 4) then 1 else 0)) * four_eq_zero
      · intro A hA
        simp only [Finset.sdiff_sdiff_eq_self hA, eq_comm (a := (#A : ZMod 4))]
        ring
  · intro A hA
    simp only [Finset.sdiff_sdiff_eq_self hA, eq_comm (a := (#A : ZMod 4))]
    ring

omit [Fintype V] in
lemma N_empty (T : V → V → ZMod 4) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → red (T x y) + red (T y x) = 1) (Y : Finset V) (hYW : Y ⊆ W)
    (hY : #Y % 4 = 0) (hY3 : 3 ≤ #Y) (k : V) : N T Y k ∅ = 2 := by
  have hsum : (#Y : ZMod 4) = 0 := by
    have h1 : ((#Y : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 4).2 (by omega)
    simpa using h1
  have h0 : N T Y k ∅ = ∑ B ∈ Y.powerset, HH T B * HH T (Y \ B) *
        (if (#B : ZMod 4) = (#(Y \ B) : ZMod 4) then 1 else 0) := by
    unfold N
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_empty]
    have h1 : PP T k ∅ = 1 := path_empty _ _ _
    rw [h1, one_mul, one_mul]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_powerset] at hB
    have h2 := card_cast hB
    rw [Finset.card_empty, D_even _ _ _ _ (by rw [← hsum, ← h2]; push_cast; ring) (by simp)]
    simp
  obtain ⟨u, hu⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
  rw [h0, sum_powerset_symm' hu]
  · conv_rhs => rw [← mul_one (2 : ZMod 4)]
    apply two_mul_eq
    rw [map_sum, map_one]
    have h3 : ∀ B ∈ (Y.erase u).powerset, red (HH T B * HH T (Y \ B) *
        (if (#B : ZMod 4) = (#(Y \ B) : ZMod 4) then 1 else 0)) =
        (if Even #B then (1 : ZMod 2) else 0) + (if B = ∅ then 1 else 0) := by
      intro B hB
      rw [Finset.mem_powerset] at hB
      have hBY : B ⊆ Y := hB.trans (Finset.erase_subset _ _)
      have huB : u ∉ B := fun h => Finset.notMem_erase u Y (hB h)
      have h4 : Y \ B ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_sdiff.2 ⟨hu, huB⟩)
      have h5 : ((#B : ZMod 4) = (#(Y \ B) : ZMod 4)) ↔ Even #B := by
        have h6 := Finset.card_sdiff_add_card_eq_card hBY
        rw [ZMod.natCast_eq_natCast_iff', Nat.even_iff]
        omega
      rw [map_mul, map_mul, red_HH T W hT B (hBY.trans hYW),
        red_HH T W hT (Y \ B) (Finset.sdiff_subset.trans hYW), ite_eq_right h4]
      simp only [h5]
      by_cases hB0 : B = ∅
      · subst hB0
        simp
        decide
      · simp only [ite_eq_right hB0]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_eq' _ ∅,
      ite_eq_left (Finset.empty_mem_powerset _), sum_even (Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hu]; omega)), Finset.card_erase_of_mem hu]
    rw [show #Y - 1 - 1 = (#Y - 3) + 1 by omega, pow_succ, two_eq_zero']
    simp
  · intro A hA
    simp only [Finset.sdiff_sdiff_eq_self hA, eq_comm (a := (#A : ZMod 4))]
    ring

omit [Fintype V] in
/-- The number of the pairs of disjoint paths through a set with an odd number of at least three vertices is odd. -/
lemma red_hH (T : V → V → ZMod 4) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → red (T x y) + red (T y x) = 1) (Z : Finset V) (hZW : Z ⊆ W)
    (hZ : Odd #Z) (hZ3 : 3 ≤ #Z) : red (hH T Z) = 1 := by
  unfold hH
  rw [map_sum]
  have h3 : ∀ B ∈ Z.powerset, red (if Even #B then HH T B * HH T (Z \ B) else 0) =
      (if Even #B then (1 : ZMod 2) else 0) + (if B = ∅ then 1 else 0) := by
    intro B hB
    rw [Finset.mem_powerset] at hB
    split_ifs with h1 h2 h2
    · subst h2
      rw [map_mul, red_HH T W hT ∅ (Finset.empty_subset _), ite_eq_left rfl, zero_mul]
      decide
    · have h4 : Z \ B ≠ ∅ := by
        intro h
        have h6 := Finset.card_sdiff_add_card_eq_card hB
        rw [h, Finset.card_empty] at h6
        rw [Nat.odd_iff] at hZ
        rw [Nat.even_iff] at h1
        omega
      rw [map_mul, red_HH T W hT B (hB.trans hZW), red_HH T W hT (Z \ B)
        (Finset.sdiff_subset.trans hZW), ite_eq_right h2, ite_eq_right h4]
      simp
    · subst h2
      simp at h1
    · simp
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_eq' _ ∅,
    ite_eq_left (Finset.empty_mem_powerset _), sum_even (Finset.card_pos.1 (by omega)),
    show #Z - 1 = (#Z - 2) + 1 by omega, pow_succ, two_eq_zero']
  simp

/-- **The count**: the sum over all divisions with a sink, modulo four. -/
theorem total (T : V → V → ZMod 4) (W : Finset V)
    (hT : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → red (T x y) + red (T y x) = 1) (s : ℕ) (hs : 1 ≤ s)
    (hW : #W = 4 * s + 1) :
    ∑ k ∈ W, F T (W.erase k) [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)]
      univ = 2 := by
  have h1 : ∀ k ∈ W, F T (W.erase k)
      [(0, T k, 1), (2, T k, 1), (1, fun _ => 1, 0), (3, fun _ => 1, 0)] univ =
      2 + 2 * ∑ U ∈ (W.erase k).powerset,
        if Odd #U then hP T k U * hH T ((W.erase k) \ U) else 0 := by
    intro k hk
    have hc : #(W.erase k) = 4 * s := by rw [Finset.card_erase_of_mem hk, hW]; rfl
    rw [F_four]
    change ∑ U ∈ (W.erase k).powerset, N T (W.erase k) k U = _
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (W.erase k)),
      N_empty T W hT (W.erase k) (Finset.erase_subset _ _) (by omega) (by omega) k]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (W.erase k)), ite_eq_right (by simp),
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.mem_erase, Finset.mem_powerset] at hU
    split_ifs with ho
    · exact N_odd T _ (by omega) k U hU.2 ho
    · rw [N_even T _ (by omega) k U hU.2 (Nat.not_odd_iff_even.1 ho)
        (Finset.nonempty_iff_ne_empty.2 hU.1), mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hW]
  have h2 : 2 * ∑ k ∈ W, ∑ U ∈ (W.erase k).powerset,
      (if Odd #U then hP T k U * hH T ((W.erase k) \ U) else 0) = 2 * 0 := by
    apply two_mul_eq
    rw [map_zero]
    have h3 : ∑ k ∈ W, ∑ U ∈ (W.erase k).powerset,
        (if Odd #U then hP T k U * hH T ((W.erase k) \ U) else 0) =
        ∑ S ∈ W.powerset, ∑ k ∈ S,
          (if Odd #(S.erase k) then hP T k (S.erase k) * hH T ((W.erase k) \ (S.erase k)) else 0) :=
      (sum_powerset_mem W (fun k U =>
        if Odd #U then hP T k U * hH T ((W.erase k) \ U) else 0)).symm
    rw [h3, map_sum]
    have h4 : ∀ S ∈ W.powerset, red (∑ k ∈ S,
        (if Odd #(S.erase k) then hP T k (S.erase k) * hH T ((W.erase k) \ (S.erase k)) else 0)) =
        if #S = 2 then 1 else 0 := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      by_cases hSe : Even #S ∧ 2 ≤ #S
      · obtain ⟨he, h2S⟩ := hSe
        have h5 : ∀ k ∈ S, (if Odd #(S.erase k) then
            hP T k (S.erase k) * hH T ((W.erase k) \ (S.erase k)) else 0) =
            hP T k (S.erase k) * hH T (W \ S) := by
          intro k hk
          have h6 : Odd #(S.erase k) := by
            rw [Finset.card_erase_of_mem hk, Nat.odd_iff]
            rw [Nat.even_iff] at he
            omega
          have h7 : (W.erase k) \ (S.erase k) = W \ S := by
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨h6, fun h8 => h7 ⟨h5, h8⟩⟩
            · rintro ⟨h5, h6⟩; exact ⟨⟨fun h7 => h6 (h7 ▸ hk), h5⟩, fun h7 => h6 h7.2⟩
          rw [ite_eq_left h6, h7]
        rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, map_mul]
        have h8 : red (∑ k ∈ S, hP T k (S.erase k)) = 2 ^ (#S - 2) := by
          rw [map_sum, ← spiders (fun x y => red (T x y)) W hT S hS h2S]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold hP
          rw [map_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          split_ifs
          · rw [map_mul, red_PP, red_PP]
          · exact map_zero _
        rw [h8]
        by_cases h9 : #S = 2
        · rw [ite_eq_left h9, h9]
          have h10 := Finset.card_sdiff_add_card_eq_card hS
          rw [red_hH T W hT (W \ S) Finset.sdiff_subset (by rw [Nat.odd_iff]; omega) (by omega)]
          simp
        · rw [ite_eq_right h9, show #S - 2 = (#S - 3) + 1 by omega, pow_succ, two_eq_zero']
          simp
      · have h5 : ∀ k ∈ S, (if Odd #(S.erase k) then
            hP T k (S.erase k) * hH T ((W.erase k) \ (S.erase k)) else 0) = 0 := by
          intro k hk
          rw [ite_eq_right]
          rw [Finset.card_erase_of_mem hk, Nat.odd_iff]
          intro h6
          apply hSe
          have h7 : 0 < #S := Finset.card_pos.2 ⟨k, hk⟩
          rw [Nat.even_iff]
          omega
        rw [Finset.sum_congr rfl h5, Finset.sum_const_zero, map_zero, ite_eq_right]
        intro h6
        exact hSe ⟨by rw [h6]; decide, by omega⟩
    rw [Finset.sum_congr rfl h4, ← Finset.sum_filter, Finset.sum_const, ← Finset.powersetCard_eq_filter,
      Finset.card_powersetCard, hW, nsmul_eq_mul, mul_one, Nat.choose_two_right]
    have h5 : (4 * s + 1) * (4 * s + 1 - 1) / 2 = 2 * (s * (4 * s + 1)) := by
      rw [Nat.add_sub_cancel]
      apply Nat.div_eq_of_eq_mul_right (by norm_num)
      ring
    rw [h5]
    push_cast
    rw [two_eq_zero', zero_mul]
  rw [h2, nsmul_eq_mul]
  push_cast
  rw [four_eq_zero]
  ring

end Total

end TournamentParity
