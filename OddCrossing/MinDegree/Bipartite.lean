import OddCrossing.MinDegree.Main

/-! The bipartite version of the lower bound for graphs with a lower bound for the degrees. The pieces are only used for the
vertices of the first class, and there is no condition on the degrees in the second class. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

theorem dB_right {G : Graph (A ⊕ B) E} (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {S : Finset A} (f : E × Bool)
    (hf : dA G f ∈ S.map (Function.Embedding.inl : A ↪ A ⊕ B)) :
    dB G f ∈ (univ : Finset B).map (Function.Embedding.inr : B ↪ A ⊕ B) := by
  obtain ⟨a, -, ha⟩ := mem_map.mp hf
  have h1 : (dA G f).isLeft ≠ (dB G f).isLeft := by
    have h2 := hG f.1
    unfold dA dB
    cases f.2
    · simpa using h2.symm
    · simpa using h2
  rw [← ha] at h1
  rcases h : dB G f with a' | b
  · rw [h] at h1; exact absurd rfl h1
  · exact mem_map.mpr ⟨b, mem_univ _, rfl⟩

/-- **The lower bound from the stars of the vertices in a set `S` in the first class of a bipartite graph.** -/
theorem bipartite_star_bound (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (S : Finset A) (N : ℕ)
    (hS : ∀ a ∈ S, N ≤ degree G (Sum.inl a)) :
    ((N : ℝ) - 4) / 32 * ((∑ a ∈ S, (degree G (Sum.inl a) : ℝ)) ^ 2 / Fintype.card B) -
      (∑ a ∈ S, (degree G (Sum.inl a) : ℝ) * (degree G (Sum.inl a) - 1)) / 2 ≤ independentOddCrossingNumber G := by
  have h := star_bound_independent G (S := S.map (Function.Embedding.inl : A ↪ A ⊕ B))
    (T := (univ : Finset B).map (Function.Embedding.inr : B ↪ A ⊕ B)) (N := N) (fun u hu => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu; exact hS a ha) (dB_right hG) (by
      rw [disjoint_left]; intro u hu hu'
      obtain ⟨a, _, rfl⟩ := mem_map.mp hu
      obtain ⟨b, _, h⟩ := mem_map.mp hu'
      exact absurd h (by simp))
  rw [sum_map, sum_map, card_map, card_univ] at h
  exact h

/-- The sum of the degrees in the first class. -/
theorem sum_degree_left (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) :
    ∑ a, degree G (Sum.inl a) = Fintype.card E := by
  rw [sum_congr rfl fun a _ => degree_eq (G := G) (Sum.inl a)]
  simp only [card_filter]
  rw [sum_comm, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun e _ => ?_
  have h := hG e
  rcases h1 : G.src e with a | b <;> rcases h2 : G.dst e with a' | b' <;> rw [h1, h2] at h <;> simp at h ⊢

/-- **The explicit bound for bipartite graphs.** All degrees in the first class are between `δ` and `Δ`. -/
theorem bipartite_degree_bound (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) {δ Δ : ℕ}
    (h1 : ∀ a, δ ≤ degree G (Sum.inl a)) (h2 : ∀ a, degree G (Sum.inl a) ≤ Δ) :
    ((δ : ℝ) - 4) * Fintype.card E ^ 2 / (32 * Fintype.card B) - ((Δ : ℝ) - 1) * Fintype.card E / 2 ≤
      independentOddCrossingNumber G := by
  have h := bipartite_star_bound G hG univ δ fun a _ => h1 a
  have h3 : ∑ a, (degree G (Sum.inl a) : ℝ) = Fintype.card E := by exact_mod_cast sum_degree_left G hG
  have h4 : ∑ a, (degree G (Sum.inl a) : ℝ) * (degree G (Sum.inl a) - 1) ≤ ((Δ : ℝ) - 1) * Fintype.card E := by
    rw [← h3, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h5 : (degree G (Sum.inl a) : ℝ) ≤ Δ := by exact_mod_cast h2 a
    have h6 : (0 : ℝ) ≤ degree G (Sum.inl a) := Nat.cast_nonneg _
    nlinarith
  rw [h3] at h
  have h5 : ((δ : ℝ) - 4) * Fintype.card E ^ 2 / (32 * Fintype.card B) =
      ((δ : ℝ) - 4) / 32 * ((Fintype.card E : ℝ) ^ 2 / Fintype.card B) := by ring
  rw [h5]
  linarith

theorem bipartite_arith {a k x t c K e m₁ m₂ N M R w : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hx : x < 1) (ht : 0 < t) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (he : 0 < e) (hN : t * (e / m₁) ≤ N) (hM : (1 - x) * e ≤ M) (hM' : M ≤ e) (hR : R ≤ K * (e / m₁) * e)
    (hw : (a * N - k) * (M ^ 2 / m₂) - R / 2 ≤ w) (h1 : 2 * k * m₁ ≤ (a * t * (1 - x) ^ 2 - c) * e)
    (h2 : K * m₂ ≤ (a * t * (1 - x) ^ 2 - c) * e) : c * (e ^ 3 / (m₁ * m₂)) ≤ w := by
  have h0 : 0 ≤ (1 - x) * e := mul_nonneg (by linarith) he.le
  have h3 : ((1 - x) * e) ^ 2 / m₂ ≤ M ^ 2 / m₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hM 2) hm₂.le
  have h4 : M ^ 2 / m₂ ≤ e ^ 2 / m₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0.trans hM) hM' 2) hm₂.le
  have h5 : 0 ≤ t * (e / m₁) := by positivity
  have h6 : t * (e / m₁) * (((1 - x) * e) ^ 2 / m₂) ≤ N * (M ^ 2 / m₂) := mul_le_mul hN h3 (by positivity) (h5.trans hN)
  have h7 : t * (e / m₁) * (((1 - x) * e) ^ 2 / m₂) = t * (1 - x) ^ 2 * (e ^ 3 / (m₁ * m₂)) := by
    field_simp
  have h8 : e ^ 2 / m₂ = m₁ * (e ^ 2 / (m₁ * m₂)) := by field_simp
  have h9 : K * (e / m₁) * e = K * m₂ * (e ^ 2 / (m₁ * m₂)) := by field_simp
  have hE : 0 ≤ e ^ 2 / (m₁ * m₂) := by positivity
  have h10 := mul_le_mul_of_nonneg_right h1 hE
  have h11 := mul_le_mul_of_nonneg_right h2 hE
  have h12 : (a * t * (1 - x) ^ 2 - c) * e * (e ^ 2 / (m₁ * m₂)) =
      a * (t * (1 - x) ^ 2 * (e ^ 3 / (m₁ * m₂))) - c * (e ^ 3 / (m₁ * m₂)) := by ring
  rw [h7] at h6
  rw [h8] at h4
  rw [h9] at hR
  rw [h12] at h10 h11
  have h13 := mul_le_mul_of_nonneg_left h6 ha.le
  have h14 := mul_le_mul_of_nonneg_left h4 hk
  linarith

/-- **From a bound for the stars of the vertices in the first class to a crossing lemma for bipartite graphs.** -/
theorem bipartite_of_star_bound {a k t c : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hc : c < a * t) (N₀ : ℕ)
    (hstar : ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → ∀ (S : Finset A) (N : ℕ), N₀ ≤ N →
        (∀ v ∈ S, N ≤ degree G (Sum.inl v)) →
          (a * N - k) * ((∑ v ∈ S, (degree G (Sum.inl v) : ℝ)) ^ 2 / Fintype.card B) -
            (∑ v ∈ S, (degree G (Sum.inl v) : ℝ) * (degree G (Sum.inl v) - 1)) / 2 ≤ independentOddCrossingNumber G) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m₁ m₂ e : ℝ),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B → e = Fintype.card E →
        C * m₁ ≤ e → C * m₂ ≤ e → (∀ a, t * (e / m₁) ≤ degree G (Sum.inl a)) →
          c * (e ^ 3 / (m₁ * m₂)) ≤ independentOddCrossingNumber G := by
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨0, fun A B E _ _ _ G m₁ m₂ e _ hm₁ hm₂ he _ _ _ => ?_⟩
    have h1 : 0 ≤ e ^ 3 / (m₁ * m₂) := by rw [he, hm₁, hm₂]; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 h1).trans (Nat.cast_nonneg _)
  have ht : 0 < t := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  -- the parameter `x`
  obtain ⟨x, hx, hx1, hxc⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ c < a * t * (1 - x) ^ 2 := by
    have h1 : ContinuousAt (fun x : ℝ => a * t * (1 - x) ^ 2) 0 := by fun_prop
    have h2 : ∀ᶠ x in nhds (0 : ℝ), c < a * t * (1 - x) ^ 2 := by
      refine h1.eventually_const_lt ?_
      simp only [sub_zero, one_pow, mul_one]
      exact hc
    have h4 : ∀ᶠ x in nhds (0 : ℝ), x < 1 := eventually_lt_nhds one_pos
    obtain ⟨x, hx⟩ := (((h2.and h4).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
    exact ⟨x, hx.2, hx.1.2, hx.1.1⟩
  obtain ⟨K, hK, hcK⟩ : ∃ K : ℝ, 16 ≤ K ∧ 4096 * c ≤ K * x ^ 2 := by
    refine ⟨max 16 (4096 * c / x ^ 2), le_max_left _ _, ?_⟩
    rw [← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  set g := a * t * (1 - x) ^ 2 - c with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨max 1 (max (32 / x) (max (2 * k / g) (max (K / g) (N₀ / t)))),
    fun A B E _ _ _ G m₁ m₂ e hG hm₁ hm₂ he hC₁ hC₂ hdeg => ?_⟩
  have h01 : 0 ≤ m₁ := by rw [hm₁]; exact Nat.cast_nonneg _
  have h02 : 0 ≤ m₂ := by rw [hm₂]; exact Nat.cast_nonneg _
  rcases h01.eq_or_lt with h01 | h01
  · rw [← h01]; simp
  rcases h02.eq_or_lt with h02 | h02
  · rw [← h02]; simp
  have hC1 : m₁ ≤ e := by
    refine le_trans ?_ hC₁
    exact le_mul_of_one_le_left h01.le (le_max_left _ _)
  have hC2 : 32 * m₂ ≤ x * e := by
    have h1 : 32 / x * m₂ ≤ e :=
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h02.le).trans hC₂
    rw [div_mul_eq_mul_div, div_le_iff₀ hx] at h1
    linarith
  have hC3 : 2 * k * m₁ ≤ g * e := by
    have h1 : 2 * k / g * m₁ ≤ e := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))) h01.le).trans hC₁
    rw [div_mul_eq_mul_div, div_le_iff₀ hg0] at h1
    linarith
  have hC4 : K * m₂ ≤ g * e := by
    have h1 : K / g * m₂ ≤ e := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) h02.le).trans hC₂
    rw [div_mul_eq_mul_div, div_le_iff₀ hg0] at h1
    linarith
  have hC5 : (N₀ : ℝ) ≤ t * (e / m₁) := by
    have h1 : N₀ / t * m₁ ≤ e := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) h01.le).trans hC₁
    rw [div_mul_eq_mul_div, div_le_iff₀ ht] at h1
    rw [← mul_div_assoc, le_div_iff₀ h01]
    linarith
  have he0 : 0 < e := h01.trans_le hC1
  have hB : 16 ≤ K * (e / m₁) := by
    have h2 : 1 ≤ e / m₁ := by rw [le_div_iff₀ h01]; linarith
    nlinarith
  have h5 : ∑ a, (degree G (Sum.inl a) : ℝ) = e := by rw [he]; exact_mod_cast sum_degree_left G hG
  rcases le_or_gt (x * e) (∑ a with K * (e / m₁) < degree G (Sum.inl a), (degree G (Sum.inl a) : ℝ)) with h1 | h1
  · have h2 := many_large G (H := ({a | K * (e / m₁) < degree G (Sum.inl a)} : Finset A).map
      (Function.Embedding.inl : A ↪ A ⊕ B)) (T := (univ : Finset B).map (Function.Embedding.inr : B ↪ A ⊕ B)) (dB_right hG)
      (y := x) (B := K * (e / m₁)) (e := e) (n := m₂) (by rw [card_map, card_univ]; exact hm₂) h02 hx he0 hB (fun v hv => by
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp ha).2.le) hC2 (by rw [sum_map]; exact h1)
    refine le_trans ?_ h2
    have h3 : x ^ 2 * (K * (e / m₁)) * e ^ 2 / (4096 * m₂) = K * x ^ 2 / 4096 * (e ^ 3 / (m₁ * m₂)) := by field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the vertices with very large degree are not used
  obtain ⟨S, hS⟩ : ∃ S : Finset A, S = ({a | (degree G (Sum.inl a) : ℝ) ≤ K * (e / m₁)} : Finset A) := ⟨_, rfl⟩
  have hM' : ∑ a ∈ S, (degree G (Sum.inl a) : ℝ) ≤ e := by
    rw [← h5]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => Nat.cast_nonneg _
  have h3 := hstar A B E G hG S ⌈t * (e / m₁)⌉₊ (by exact_mod_cast hC5.trans (Nat.le_ceil _))
    fun a _ => Nat.ceil_le.mpr (hdeg a)
  rw [← hm₂] at h3
  refine bipartite_arith (K := K) ha hk hx1 ht h01 h02 he0 (Nat.le_ceil _) ?_ hM' ?_ h3 hC3 hC4
  · have h6 : ∑ a ∈ S, (degree G (Sum.inl a) : ℝ) +
        ∑ a with K * (e / m₁) < degree G (Sum.inl a), (degree G (Sum.inl a) : ℝ) = e := by
      have h8 := sum_filter_add_sum_filter_not univ (fun a => (degree G (Sum.inl a) : ℝ) ≤ K * (e / m₁))
        fun a => (degree G (Sum.inl a) : ℝ)
      simp only [not_le] at h8
      rw [hS]; exact h8.trans h5
    linarith
  · have h7 := sum_square_le (G := G) (S := S.map (Function.Embedding.inl : A ↪ A ⊕ B)) (B := K * (e / m₁)) (M := e)
      (fun v hv => by
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
        rw [hS, mem_filter] at ha; exact ha.2) (by rw [sum_map]; exact hM') (by positivity)
    rw [sum_map] at h7
    exact h7

end OddCrossing
