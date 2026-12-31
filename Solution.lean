import OddCrossing

/-!
# A crossing lemma for the independent odd crossing number: the theorems of the paper

The statements are the ones in `Challenge.lean`, in the same order.
-/

open OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

noncomputable section

/-- The independent odd crossing number is at most the crossing number. So all lower bounds below also hold for the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  obtain ⟨D₀⟩ := OAI.Paper170.admissible_drawing_exists G
  obtain ⟨D, hD⟩ := OAI.Paper170Geometry.crossingCount_attainment D₀
  rw [← hD]
  exact (Nat.sInf_le (Set.mem_range_self D)).trans (independentOddCount_le D)

/-- **The crossing lemma with the constant `8 / 135`, for all graphs.** With `c = e / n` the last factor is `1 - 3 / (2 * c - 15)`. -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (h : 9 * n ≤ e) :
    8 / 135 * (e ^ 3 / n ^ 2) * (1 - 3 * n / (2 * e - 15 * n)) ≤ independentOddCrossingNumber G := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · rw [hn, h0]; simp
  have h1 := cubic_bound G 4 (by norm_num) (fun d hd => ?_) hn he (by rw [hn]; exact_mod_cast h0) (by push_cast; linarith)
  · refine le_trans (le_of_eq ?_) h1
    rw [show 3 * (((4 : ℕ) : ℝ) + 1) * n = 15 * n by push_cast; ring, show 2 / 27 * (((4 : ℕ) : ℝ) / ((4 : ℕ) + 1)) = 8 / 135 by norm_num]
  · have h2 := detector_three (d := d) (by omega)
    rwa [show d - 6 = d - 4 - 2 by omega] at h2

/-- Every constant below `8 / 135` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 8 / 135) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  rcases le_or_gt k 0 with hk0 | hk0
  · refine ⟨0, fun V E _ _ G n e hn he _ => ?_⟩
    have h1 : 0 ≤ e ^ 3 / n ^ 2 := by rw [he]; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hk0 h1).trans (Nat.cast_nonneg _)
  -- the relative loss
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - 135 / 8 * k := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : 3 ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith
  refine ⟨(15 + 3 / ε) / 2, fun V E _ _ G n e hn he hC => ?_⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  refine le_trans ?_ (crossing_lemma G hn he (by nlinarith))
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have h1 : 3 / ε * n ≤ 2 * e - 15 * n := by linarith
  have h2 : 0 < 3 / ε * n := by positivity
  have h3 : 3 * n / (2 * e - 15 * n) ≤ ε := by
    rw [div_le_iff₀ (h2.trans_le h1)]
    calc 3 * n = ε * (3 / ε * n) := by field_simp
      _ ≤ ε * (2 * e - 15 * n) := mul_le_mul_of_nonneg_left h1 hε0.le
  have h4 : 0 ≤ 8 / 135 * (e ^ 3 / n ^ 2) := by rw [he]; positivity
  calc k * (e ^ 3 / n ^ 2) = 8 / 135 * (e ^ 3 / n ^ 2) * (1 - ε) := by rw [hε]; ring
    _ ≤ 8 / 135 * (e ^ 3 / n ^ 2) * (1 - 3 * n / (2 * e - 15 * n)) := mul_le_mul_of_nonneg_left (by linarith) h4

/-- **The crossing lemma for bipartite graphs.** The classes have `m₁` and `m₂` vertices. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) (h : 15 * m₁ ≤ e) :
    4 / 135 * (e ^ 3 / (m₁ * m₂)) * (1 - 3 * m₂ / e) ≤ independentOddCrossingNumber G := by
  have h1 := bipartite_cubic G hG (q := 4) (by norm_num) (fun d hd => ?_) hm₁ hm₂ he (by push_cast; linarith)
  · refine le_trans (le_of_eq ?_) h1
    rw [show ((4 : ℕ) : ℝ) / (27 * ((4 : ℕ) + 1)) = 4 / 135 by norm_num]
  · have h2 := detector_three (d := d) (by omega)
    rwa [show d - 6 = d - 4 - 2 by omega] at h2

/-- **The local form for the smaller degree three.** For every tournament with `B + 5` vertices the form on the polynomials of
degree less than `4` in the first and less than `B` in the second variable is nonsingular. -/
theorem localForm_nonsingular {ι : Type} [Fintype ι] (B : ℕ) (hι : Fintype.card ι = B + 5) (L : ι → ι → Prop)
    (hL : IsTournament L) (P : Fin 4 → Fin B → RatFun ι) (hP : ∀ Q : Fin 4 → Fin B → RatFun ι, localForm var L P Q = 0) :
    P = 0 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · funext a b; exact b.elim0
  have h1 : RadicalBound 4 B 0 := by
    rw [radicalBound_zero_iff (by norm_num) hB, show 4 + B + 1 = B + 5 by omega, show B - 1 = B + 5 - 6 by omega]
    exact detector_three (by omega)
  have h2 : Module.finrank (RatFun ι) (radical (var : ι → RatFun ι) L 4 B) ≤ 0 := by
    exact_mod_cast h1.of_card (by rw [hι]; omega) hL
  have h3 : P ∈ radical (var : ι → RatFun ι) L 4 B := hP
  rwa [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h2), Submodule.mem_bot] at h3

/-- **Graphs with a lower bound for the degrees.** Let all degrees be at least `t` times the average degree `2 * e / n`. Then every
constant below `t / 16` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. There is no condition on the largest
degree. -/
theorem crossing_lemma_min_degree {t k : ℝ} (hk : k < t / 16) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → (∀ v, t * (2 * e / n) ≤ degree G v) → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  rcases le_or_gt k 0 with hk0 | hk0
  · refine ⟨0, fun V E _ _ G n e hn he _ _ => ?_⟩
    have h1 : 0 ≤ e ^ 3 / n ^ 2 := by rw [he]; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hk0 h1).trans (Nat.cast_nonneg _)
  obtain ⟨C, h⟩ := large_fraction_bound (t := t) (m := 1) (c := k) (by linarith) one_pos (by linarith)
  refine ⟨C, fun V E _ _ G n e hn he hC hdeg => h V E G n e hn he hC ?_⟩
  rw [Finset.filter_true_of_mem fun v _ => hdeg v, one_mul, he]
  exact le_of_eq (by exact_mod_cast (sum_degree G).symm)

/-- **Bipartite graphs with a lower bound for the degrees in the first class.** Let all degrees in the first class be at least `t`
times their average `e / m₁`. Then every constant below `t / 32` is possible for all graphs with `e ≥ C * m₁` and `e ≥ C * m₂`.
There is no condition on the degrees in the second class. -/
theorem crossing_lemma_min_degree_bipartite {t k : ℝ} (hk : k < t / 32) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m₁ m₂ e : ℝ),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B → e = Fintype.card E →
        C * m₁ ≤ e → C * m₂ ≤ e → (∀ a, t * (e / m₁) ≤ degree G (Sum.inl a)) →
          k * (e ^ 3 / (m₁ * m₂)) ≤ independentOddCrossingNumber G := by
  refine bipartite_of_star_bound (a := 1 / 32) (k := 4 / 32) (by norm_num) (by norm_num) (by linarith) 0
    fun A B E _ _ _ G hG S N _ hS => ?_
  refine le_trans (le_of_eq ?_) (bipartite_star_bound G hG S N hS)
  ring

/-- It is enough that the vertices with a degree of at least `t` times the average degree have at least the fraction `m` of all
endpoints of edges. -/
theorem crossing_lemma_large_fraction {t m k : ℝ} (ht : 0 < t) (hm : 0 < m) (hk : k < t * m ^ 2 / 16) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → m * (2 * e) ≤ ∑ v with t * (2 * e / n) ≤ degree G v, (degree G v : ℝ) →
        k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G :=
  large_fraction_bound ht hm hk

/-- An explicit bound in terms of the smallest degree `δ` and the largest degree `Δ`. -/
theorem min_degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {δ Δ : ℕ} (h1 : ∀ v, δ ≤ degree G v)
    (h2 : ∀ v, degree G v ≤ Δ) :
    (δ : ℝ) * Fintype.card E ^ 2 / (32 * Fintype.card V) - 9 / 16 * (Δ * Fintype.card E) ≤ independentOddCrossingNumber G :=
  min_degree_crossing_lemma G h1 h2

/-- The same for bipartite graphs. All degrees in the first class are between `δ` and `Δ`. -/
theorem min_degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {δ Δ : ℕ} (h1 : ∀ a, δ ≤ degree G (Sum.inl a))
    (h2 : ∀ a, degree G (Sum.inl a) ≤ Δ) :
    ((δ : ℝ) - 4) * Fintype.card E ^ 2 / (32 * Fintype.card B) - ((Δ : ℝ) - 1) * Fintype.card E / 2 ≤
      independentOddCrossingNumber G :=
  bipartite_degree_bound G hG h1 h2

/-- **Regular graphs**, with the constant `1 / 16`. With `c = e / n` the last factor is `1 - 18 / c`. -/
theorem regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    e ^ 3 / (16 * n ^ 2) * (1 - 18 * n / e) ≤ independentOddCrossingNumber G := by
  refine le_trans (le_of_eq ?_) (min_degree_crossing_lemma G (fun v => (hd v).ge) fun v => (hd v).le)
  have h1 : n * d = 2 * e := by
    have h2 := sum_degree G
    rw [Finset.sum_congr rfl fun v _ => hd v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    rw [hn, he]; exact_mod_cast h2
  rw [← hn, ← he]
  rcases eq_or_ne e 0 with h0 | h0
  · rw [h0]; simp
  have h2 : n ≠ 0 := fun h => h0 (by rw [h, zero_mul] at h1; linarith)
  have h3 : (d : ℝ) = 2 * e / n := by rw [eq_div_iff h2]; linarith
  rw [h3]; field_simp; ring

/-- **Regular bipartite graphs**, with the constant `1 / 8`. With `c = e / n` the last factor is `1 - 10 / c`. -/
theorem regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    e ^ 3 / (8 * n ^ 2) * (1 - 10 * n / e) ≤ independentOddCrossingNumber G := by
  have h := bipartite_degree_bound G hG (δ := d) (Δ := d) (fun a => (hd _).ge) fun a => (hd _).le
  have h1 : (Fintype.card A : ℝ) * d = e := by
    have h2 := sum_degree_left G hG
    rw [Finset.sum_congr rfl fun a _ => hd (Sum.inl a), Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    rw [he]; exact_mod_cast h2
  have h2 : n * d = 2 * e := by
    have h2 := sum_degree G
    rw [Finset.sum_congr rfl fun v _ => hd v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    rw [hn, he]; exact_mod_cast h2
  rw [Fintype.card_sum, Nat.cast_add] at hn
  rw [← he] at h
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  rcases he0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  -- the two classes have the same size
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Fintype.card A := ⟨_, rfl⟩
  rw [← ha] at h1 hn
  have hd0 : (d : ℝ) ≠ 0 := fun h3 => by rw [h3, mul_zero] at h1; exact h0.ne h1
  have ha0 : a ≠ 0 := fun h3 => by rw [h3, zero_mul] at h1; exact h0.ne h1
  have h3 : n = 2 * a := mul_right_cancel₀ hd0 (by rw [h2, ← h1]; ring)
  have h4 : (Fintype.card B : ℝ) = a := by linarith
  refine le_trans ?_ h
  have h5 : e ^ 3 / (8 * n ^ 2) * (1 - 10 * n / e) + e / 2 = ((d : ℝ) - 4) * e ^ 2 / (32 * a) - ((d : ℝ) - 1) * e / 2 := by
    rw [h3, ← h1]; field_simp; ring
  rw [h4, ← h5]
  linarith

end

end OddCrossing
