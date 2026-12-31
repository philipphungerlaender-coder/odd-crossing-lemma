import OddCrossing.Partition.Average

/-! Bipartite graphs and one fixed value of the smaller degree. A random part of the second class gives a cubic bound with the
constant `q / (27 * (q + 1))` for `e ^ 3 / (m₁ * m₂)`. For `q = 4` this is `4 / 135`. The bound is explicit. -/

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Sampling

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

omit [Fintype A] in
/-- The pairs of edges with both endpoints of the second class in a random set. -/
theorem sum_wt_pairs {α β : ℝ} (h : α + β = 1) {a : E → A} {b : E → B} (J : E → E → ZMod 2) :
    ∑ S : Finset B, wt α β S * (oddCard (fun e : {e // b e ∈ S} => a e.val) (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S}))
      fun e f => J e.val f.val) = α ^ 2 * oddCard a b J := by
  have h1 : ∀ S : Finset B, wt α β S * (oddCard (fun e : {e // b e ∈ S} => a e.val)
      (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S})) fun e f => J e.val f.val) =
      ∑ e, ∑ f, if a e ≠ a f ∧ b e ≠ b f ∧ J e f = 1 then (if b e ∈ S ∧ b f ∈ S then wt α β S else 0) else 0 := by
    intro S
    have h2 : (oddCard (fun e : {e // b e ∈ S} => a e.val) (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S}))
        fun e f => J e.val f.val) =
        #{ef : E × E | (a ef.1 ≠ a ef.2 ∧ b ef.1 ≠ b ef.2 ∧ J ef.1 ef.2 = 1) ∧ (b ef.1 ∈ S ∧ b ef.2 ∈ S)} := by
      unfold oddCard
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨(x.val.1.val, x.val.2.val), ⟨x.property.1, fun h' => x.property.2.1 (Subtype.ext h'), x.property.2.2⟩,
            x.val.1.property, x.val.2.property⟩
          invFun := fun x => ⟨(⟨x.val.1, x.property.2.1⟩, ⟨x.val.2, x.property.2.2⟩), x.property.1.1,
            fun h' => x.property.1.2.1 (congrArg Subtype.val h'), x.property.1.2.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
    rw [h2, card_filter, Nat.cast_sum, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    by_cases h3 : a e ≠ a f ∧ b e ≠ b f ∧ J e f = 1 <;> by_cases h4 : b e ∈ S ∧ b f ∈ S <;> simp [h3, h4]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, sum_congr rfl fun e _ => sum_comm]
  have h5 : ∀ e f, (∑ S : Finset B, if a e ≠ a f ∧ b e ≠ b f ∧ J e f = 1 then
      (if b e ∈ S ∧ b f ∈ S then wt α β S else 0) else 0) = if a e ≠ a f ∧ b e ≠ b f ∧ J e f = 1 then α ^ 2 else 0 := by
    intro e f
    split_ifs with h6
    · have h7 := sum_wt h ({b e, b f} : Finset B) ∅ (disjoint_empty_right _)
      rw [card_pair h6.2.1, card_empty, pow_zero, mul_one] at h7
      rw [← h7]
      refine sum_congr rfl fun S _ => ?_
      simp only [insert_subset_iff, singleton_subset_iff, disjoint_empty_left, and_true]
    · simp
  rw [sum_congr rfl fun e _ => sum_congr rfl fun f _ => h5 e f]
  have h6 : (oddCard a b J : ℝ) = ∑ e, ∑ f, if a e ≠ a f ∧ b e ≠ b f ∧ J e f = 1 then (1 : ℝ) else 0 := by
    unfold oddCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    push_cast
    rfl
  rw [h6, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun f _ => by split_ifs <;> simp

/-- **The linear inequality for a random part of the second class.** -/
theorem bipartite_sampled (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {q : ℕ} (hq : 1 ≤ q)
    (hD : ∀ d, q + 2 ≤ d → Detector d (q - 1) (d - q - 2)) (p : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    (p * q : ℝ) * (β * Fintype.card E - (q + 1) * Fintype.card A - (p + 1) * (β * Fintype.card B)) ≤
      β ^ 2 * independentOddCrossingNumber G := by
  obtain ⟨D, hDn⟩ := exists_independentOddCount G
  obtain ⟨a, b, hab⟩ := exists_ends G hG
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  have h0 : β + (1 - β) = 1 := by ring
  have h1 : ∀ S : Finset B, 2 * ((p * q : ℝ) * ((Fintype.card {e // b e ∈ S} : ℝ) - (q + 1) * Fintype.card A - (p + 1) * #S)) ≤
      oddCard (fun e : {e // b e ∈ S} => a e.val) (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S}))
        fun e f => parityForm G ρ ε e.val f.val := by
    intro S
    have hinj : ∀ f g : {e // b e ∈ S}, a f.val = a g.val →
        (⟨b f.val, f.property⟩ : {j // j ∈ S}) = ⟨b g.val, g.property⟩ → f = g := fun f g h2 h3 =>
      Subtype.ext (hab.injective _ _ h2 (congrArg Subtype.val h3))
    have hpq : (0 : ℝ) ≤ p * q := by positivity
    by_cases h' : p < Fintype.card A ∨ q < Fintype.card {j // j ∈ S}
    · have hends : Ends G (Sum.inl : A → A ⊕ B) (fun j : {j // j ∈ S} => (Sum.inr j.val : A ⊕ B)) Subtype.val
          (fun e : {e // b e ∈ S} => a e.val) (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S})) := fun e => hab e.val
      have h2 := par_bound_detector (J := fun e f : {e // b e ∈ S} => parityForm G ρ ε e.val f.val) hinj
        (par_of_ends hends Sum.inl_injective (fun x y h => Subtype.ext (Sum.inr_injective h)) (fun _ _ => Sum.inl_ne_inr)
          Subtype.val_injective hε) p q h' fun i hi => radical_of_detector hq hi (hD _ hi)
      rw [Fintype.card_coe] at h2
      have h3 : 2 * ((p * q : ℝ) * ((Fintype.card {e // b e ∈ S} : ℝ) - (q + 1) * Fintype.card A - (p + 1) * #S +
          (p + 1) * (q + 1))) ≤ oddCard (fun e : {e // b e ∈ S} => a e.val)
            (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S})) fun e f => parityForm G ρ ε e.val f.val := by exact_mod_cast h2
      refine le_trans ?_ h3
      have h4 : (0 : ℝ) ≤ p * q * ((p + 1) * (q + 1)) := by positivity
      linarith
    · push Not at h'
      rw [Fintype.card_coe] at h'
      have h2 := card_edges_le hinj
      rw [Fintype.card_coe] at h2
      have h3 : (Fintype.card {e // b e ∈ S} : ℝ) ≤ Fintype.card A * #S := by exact_mod_cast h2
      have h4 : (#S : ℝ) ≤ q := by exact_mod_cast h'.2
      have h5 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have h7 : (0 : ℝ) ≤ (p + 1) * #S := by positivity
      have h8 : (Fintype.card {e // b e ∈ S} : ℝ) - (q + 1) * Fintype.card A - (p + 1) * #S ≤ 0 := by linarith
      have h9 := mul_nonpos_of_nonneg_of_nonpos hpq h8
      have h10 : (0 : ℝ) ≤ oddCard (fun e : {e // b e ∈ S} => a e.val) (fun e => (⟨b e.val, e.property⟩ : {j // j ∈ S}))
        fun e f => parityForm G ρ ε e.val f.val := Nat.cast_nonneg _
      linarith
  have h2 := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (h1 S) (wt_nonneg hβ (sub_nonneg.mpr hβ1) S)
  have h3 : (oddCard a b fun e f => parityForm G ρ ε e f) = 2 * independentOddCount D := oddCard_drawing hab D hJ
  rw [sum_wt_pairs h0 fun e f => parityForm G ρ ε e f, h3, hDn] at h2
  have h4 : ∑ S : Finset B, wt β (1 - β) S * Fintype.card {e // b e ∈ S} = β * Fintype.card E := by
    have h5 : ∀ S : Finset B, wt β (1 - β) S * Fintype.card {e // b e ∈ S} =
        ∑ e, if ({b e} : Finset B) ⊆ S ∧ Disjoint ∅ S then wt β (1 - β) S else 0 := by
      intro S
      simp only [singleton_subset_iff, disjoint_empty_left, and_true]
      rw [Fintype.card_subtype, card_filter, Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [sum_congr rfl fun S _ => h5 S, sum_comm, sum_congr rfl fun e _ => sum_wt h0 {b e} ∅ (disjoint_empty_right _)]
    simp [mul_comm]
  have h5 : ∑ S : Finset B, wt β (1 - β) S * (2 * ((p * q : ℝ) * ((Fintype.card {e // b e ∈ S} : ℝ) - (q + 1) * Fintype.card A -
      (p + 1) * #S))) = 2 * ((p * q : ℝ) * (β * Fintype.card E - (q + 1) * Fintype.card A - (p + 1) * (β * Fintype.card B))) := by
    have h6 : ∀ S : Finset B, wt β (1 - β) S * (2 * ((p * q : ℝ) * ((Fintype.card {e // b e ∈ S} : ℝ) -
        (q + 1) * Fintype.card A - (p + 1) * #S))) = 2 * (p * q) * (wt β (1 - β) S * Fintype.card {e // b e ∈ S}) -
          2 * (p * q) * ((q + 1) * Fintype.card A) * wt β (1 - β) S - 2 * (p * q) * (p + 1) * (wt β (1 - β) S * #S) := by
      intro S; ring
    rw [sum_congr rfl fun S _ => h6 S, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h4, sum_wt_one h0,
      sum_wt_card h0]
    ring
  rw [h5] at h2
  push_cast at h2
  linarith

/-- **The cubic bound for bipartite graphs from the local form with one fixed degree**, with explicit error terms. The first class
has `m₁` vertices with `3 * (q + 1) * m₁ ≤ e`, the second class has `m₂` vertices. -/
theorem bipartite_cubic (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {q : ℕ} (hq : 1 ≤ q)
    (hD : ∀ d, q + 2 ≤ d → Detector d (q - 1) (d - q - 2)) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) (h : 3 * (q + 1) * m₁ ≤ e) :
    q / (27 * (q + 1)) * (e ^ 3 / (m₁ * m₂)) * (1 - 3 * m₂ / e) ≤ independentOddCrossingNumber G := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hI : (0 : ℝ) ≤ independentOddCrossingNumber G := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | h0
  · rw [he, h0]; simp
  have he0 : 0 < e := by rw [he]; exact_mod_cast h0
  obtain ⟨f⟩ : Nonempty E := Fintype.card_pos_iff.mp h0
  obtain ⟨a, b, _⟩ := exists_ends G hG
  have hm₁0 : 0 < m₁ := by rw [hm₁]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨a f⟩
  have hm₂0 : 0 < m₂ := by rw [hm₂]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨b f⟩
  -- the parameters
  obtain ⟨y, hy⟩ : ∃ y, y = e / (3 * m₂) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hey : e = 3 * m₂ * y := by rw [hy]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = 3 * (q + 1) * m₁ / e := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one he0]; exact h
  have hβe : β * e = 3 * (q + 1) * m₁ := by rw [hβ]; field_simp
  obtain ⟨p, hp⟩ : ∃ p, p = ⌊y⌋₊ := ⟨_, rfl⟩
  have hp1 : (p : ℝ) ≤ y := hp ▸ Nat.floor_le hy0.le
  have hp2 : y < p + 1 := hp ▸ Nat.lt_floor_add_one _
  have h1 := bipartite_sampled G hG hq hD p hβ0.le hβ1
  rw [← hm₁, ← hm₂, ← he] at h1
  have h2 : (p * q : ℝ) * (β * e - (q + 1) * m₁ - (p + 1) * (β * m₂)) = q * β * m₂ * (p * (2 * y - p - 1)) := by
    have h3 : (q + 1) * m₁ = β * e / 3 := by rw [hβe]; ring
    rw [h3, hey]; ring
  have h3 : y * (y - 1) ≤ p * (2 * y - p - 1) := by nlinarith
  have h4 : β * (q * m₂ * (y * (y - 1))) ≤ β * (β * independentOddCrossingNumber G) := by
    have h5 : q * β * m₂ * (y * (y - 1)) ≤ β ^ 2 * independentOddCrossingNumber G :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h2 ▸ h1)
    linarith
  have h5 := le_of_mul_le_mul_left h4 hβ0
  refine le_of_mul_le_mul_left ?_ hβ0
  refine le_trans (le_of_eq ?_) h5
  have h6 : 1 - 3 * m₂ / e = (y - 1) / y := by rw [hey]; field_simp
  rw [h6, hβ]
  have h7 : e ≠ 0 := he0.ne'
  rw [hey]
  field_simp
  ring

end Sampling

end OddCrossing
