import OddCrossing.MinDegree.Threshold
import OddCrossing.MinDegree.LargeDegrees

/-! The lower bound with the constant `1/16` without a condition on the largest degree. If many edges have an endpoint with a
very large degree, then the crossing number is large anyway. Otherwise these vertices are not used for the pieces. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The case with many edges at vertices with degree at least `B`. All neighbours of these vertices are in `T`. -/
theorem many_large (G : Graph V E) {H T : Finset V} (hT : ∀ f, dA G f ∈ H → dB G f ∈ T) {y B e n : ℝ} (hn : n = #T)
    (hn0 : 0 < n) (hy : 0 < y) (he : 0 < e) (hB : 16 ≤ B) (hdeg : ∀ v ∈ H, B ≤ degree G v) (hen : 32 * n ≤ y * e)
    (h : y * e ≤ ∑ v ∈ H, (degree G v : ℝ)) :
    y ^ 2 * B * e ^ 2 / (4096 * n) ≤ independentOddCrossingNumber G := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ v ∈ H, (degree G v : ℝ) := ⟨_, rfl⟩
  rw [← hS] at h
  have hS0 : 0 < S := (by positivity : 0 < y * e).trans_le h
  have h1 : (#H : ℝ) * B ≤ S := by
    rw [hS, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hdeg
  have hh : (0 : ℝ) < #H := by
    rcases H.eq_empty_or_nonempty with h2 | h2
    · rw [hS, h2, sum_empty] at hS0; exact absurd hS0 (lt_irrefl _)
    · exact_mod_cast h2.card_pos
  refine le_trans ?_ (large_degree_bound_of_neighbors G hT hn rfl hS hn0 hh
    (by linarith [mul_le_mul_of_nonneg_left hB hh.le]) (hen.trans h))
  have h3 : (y * e) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : y ^ 2 * B * e ^ 2 * #H ≤ S ^ 3 := by
    calc y ^ 2 * B * e ^ 2 * #H = (y * e) ^ 2 * (#H * B) := by ring
      _ ≤ S ^ 2 * S := mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = S ^ 3 := by ring
  calc y ^ 2 * B * e ^ 2 * (4096 * n * #H) = y ^ 2 * B * e ^ 2 * #H * (4096 * n) := by ring
    _ ≤ S ^ 3 * (4096 * n) := mul_le_mul_of_nonneg_right h4 (by positivity)

theorem large_fraction_arith {a k x t m c K e n N M R w : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hxm : x < m) (ht : 0 < t) (hn : 0 < n)
    (he : 0 < e) (hN : t * (2 * e / n) ≤ N) (hM : 2 * (m - x) * e ≤ M) (hM' : M ≤ 2 * e)
    (hR : R ≤ K * (2 * e / n) * (2 * e)) (hw : (a * N - k) * (M ^ 2 / n) - R / 4 ≤ w)
    (hC : (K + 4 * k) * n ≤ (8 * a * t * (m - x) ^ 2 - c) * e) : c * (e ^ 3 / n ^ 2) ≤ w := by
  have h0 : 0 ≤ 2 * (m - x) * e := mul_nonneg (by linarith) he.le
  have h1 : (2 * (m - x) * e) ^ 2 / n ≤ M ^ 2 / n := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hM 2) hn.le
  have h2 : M ^ 2 / n ≤ (2 * e) ^ 2 / n := div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0.trans hM) hM' 2) hn.le
  have h3 : 0 ≤ t * (2 * e / n) := by positivity
  have h4 : t * (2 * e / n) * ((2 * (m - x) * e) ^ 2 / n) ≤ N * (M ^ 2 / n) := mul_le_mul hN h1 (by positivity) (h3.trans hN)
  have h5 : t * (2 * e / n) * ((2 * (m - x) * e) ^ 2 / n) = 8 * t * (m - x) ^ 2 * (e ^ 3 / n ^ 2) := by field_simp; ring
  have h6 : (2 * e) ^ 2 / n = 4 * (n * (e ^ 2 / n ^ 2)) := by field_simp; ring
  have h7 : K * (2 * e / n) * (2 * e) = 4 * (K * n * (e ^ 2 / n ^ 2)) := by field_simp; ring
  have h8 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ e ^ 2 / n ^ 2)
  have h9 : (8 * a * t * (m - x) ^ 2 - c) * e * (e ^ 2 / n ^ 2) =
      a * (8 * t * (m - x) ^ 2 * (e ^ 3 / n ^ 2)) - c * (e ^ 3 / n ^ 2) := by ring
  rw [h5] at h4
  rw [h6] at h2
  rw [h7] at hR
  rw [h9] at h8
  have h10 := mul_le_mul_of_nonneg_left h4 ha.le
  have h11 := mul_le_mul_of_nonneg_left h2 hk
  linarith

/-- The product of a degree and the degree minus one, for all vertices with degree at most `B`. -/
theorem sum_square_le {S : Finset V} {B M : ℝ} (hB : ∀ v ∈ S, (degree G v : ℝ) ≤ B)
    (hM : ∑ v ∈ S, (degree G v : ℝ) ≤ M) (hB0 : 0 ≤ B) : ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1) ≤ B * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hB0)
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  have h8 : (0 : ℝ) ≤ degree G v := Nat.cast_nonneg _
  have h9 := hB v hv
  nlinarith

/-- **From a bound for the stars of the vertices in a set to a crossing lemma.** The bound is linear in the smallest degree `N`
in the set, for all `N ≥ N₀`. Vertices with very large degree are not used, or they give many crossings. -/
theorem large_fraction_of_star_bound {a k t m c : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (ht : 0 < t) (hm : 0 < m)
    (hc : c < 8 * a * t * m ^ 2) (N₀ : ℕ)
    (hstar : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (S : Finset V) (N : ℕ), N₀ ≤ N →
      (∀ u ∈ S, N ≤ degree G u) → (a * N - k) * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / Fintype.card V) -
        (∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) / 4 ≤ independentOddCrossingNumber G) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → m * (2 * e) ≤ ∑ v with t * (2 * e / n) ≤ degree G v, (degree G v : ℝ) →
        c * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨0, fun V E _ _ G n e hn he _ _ => ?_⟩
    have h1 : 0 ≤ e ^ 3 / n ^ 2 := by rw [he]; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 h1).trans (Nat.cast_nonneg _)
  -- the parameter `x`
  obtain ⟨x, hx, hxm, hxc⟩ : ∃ x : ℝ, 0 < x ∧ x < m ∧ c < 8 * a * t * (m - x) ^ 2 := by
    have h1 : ContinuousAt (fun x : ℝ => 8 * a * t * (m - x) ^ 2) 0 := by fun_prop
    have h2 : ∀ᶠ x in nhds (0 : ℝ), c < 8 * a * t * (m - x) ^ 2 := by
      refine h1.eventually_const_lt ?_
      simp only [sub_zero]
      exact hc
    have h4 : ∀ᶠ x in nhds (0 : ℝ), x < m := eventually_lt_nhds hm
    obtain ⟨x, hx⟩ := (((h2.and h4).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
    exact ⟨x, hx.2, hx.1.2, hx.1.1⟩
  obtain ⟨K, hK8, hcK⟩ : ∃ K : ℝ, 8 ≤ K ∧ 512 * c ≤ K * x ^ 2 := by
    refine ⟨max 8 (512 * c / x ^ 2), le_max_left _ _, ?_⟩
    rw [← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  set g := 8 * a * t * (m - x) ^ 2 - c with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨max 1 (max (16 / x) (max ((K + 4 * k) / g) (N₀ / (2 * t)))), fun V E _ _ G n e hn he hC hS => ?_⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with hn0 | hn0
  · rw [← hn0]; simp
  have hC1 : n ≤ e := by
    refine le_trans ?_ hC
    exact le_mul_of_one_le_left hn0.le (le_max_left _ _)
  have hC2 : 32 * n ≤ 2 * x * e := by
    have h1 : 16 / x * n ≤ e :=
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn0.le).trans hC
    rw [div_mul_eq_mul_div, div_le_iff₀ hx] at h1
    linarith
  have hC3 : (K + 4 * k) * n ≤ g * e := by
    have h1 : (K + 4 * k) / g * n ≤ e := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))) hn0.le).trans hC
    rw [div_mul_eq_mul_div, div_le_iff₀ hg0] at h1
    linarith
  have hC4 : (N₀ : ℝ) ≤ t * (2 * e / n) := by
    have h1 : N₀ / (2 * t) * n ≤ e := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))) hn0.le).trans hC
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    linarith
  have he0 : 0 < e := hn0.trans_le hC1
  have hB : 16 ≤ K * (2 * e / n) := by
    have h2 : 2 ≤ 2 * e / n := by rw [le_div_iff₀ hn0]; linarith
    nlinarith
  rcases le_or_gt (2 * x * e) (∑ v with K * (2 * e / n) < degree G v, (degree G v : ℝ)) with h1 | h1
  · refine le_trans ?_ (many_large G (T := univ) (fun _ _ => mem_univ _) (n := n) (by rw [card_univ]; exact hn) hn0
      (by positivity : 0 < 2 * x) he0 hB (fun v hv => (mem_filter.mp hv).2.le) hC2 h1)
    have h2 : (2 * x) ^ 2 * (K * (2 * e / n)) * e ^ 2 / (4096 * n) = K * x ^ 2 / 512 * (e ^ 3 / n ^ 2) := by
      field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the vertices with very large degree are not used
  have h5 : ∑ v, (degree G v : ℝ) = 2 * e := by rw [he]; exact_mod_cast sum_degree G
  obtain ⟨S, hS'⟩ : ∃ S : Finset V, S = ({v | t * (2 * e / n) ≤ degree G v ∧ (degree G v : ℝ) ≤ K * (2 * e / n)} : Finset V) :=
    ⟨_, rfl⟩
  have hM' : ∑ v ∈ S, (degree G v : ℝ) ≤ 2 * e := by
    rw [← h5]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => Nat.cast_nonneg _
  have h3 := hstar V E G S ⌈t * (2 * e / n)⌉₊ (by exact_mod_cast hC4.trans (Nat.le_ceil _)) fun v hv => by
    rw [hS', mem_filter] at hv; exact Nat.ceil_le.mpr hv.2.1
  rw [← hn] at h3
  refine large_fraction_arith (K := K) ha hk hxm ht hn0 he0 (Nat.le_ceil _) ?_ hM' ?_ h3 hC3
  · have h6 : ∑ v with t * (2 * e / n) ≤ degree G v, (degree G v : ℝ) ≤
        ∑ v ∈ S, (degree G v : ℝ) + ∑ v with K * (2 * e / n) < degree G v, (degree G v : ℝ) := by
      rw [← sum_union (by
        rw [disjoint_left]; intro v hv hv'
        rw [hS', mem_filter] at hv; rw [mem_filter] at hv'
        exact absurd hv'.2 (not_lt.mpr hv.2.2))]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => Nat.cast_nonneg _
      rw [mem_filter] at hv
      rw [mem_union, hS', mem_filter, mem_filter]
      rcases le_or_gt (degree G v : ℝ) (K * (2 * e / n)) with h7 | h7
      · exact Or.inl ⟨mem_univ _, hv.2, h7⟩
      · exact Or.inr ⟨mem_univ _, h7⟩
    linarith
  · refine sum_square_le (fun v hv => ?_) hM' (by positivity)
    rw [hS', mem_filter] at hv; exact hv.2.2

/-- **A crossing lemma for all graphs, in terms of the vertices with a degree of at least `t` times the average degree.** If
these vertices have at least the fraction `m` of all endpoints of edges, then every constant below `t * m ^ 2 / 16` is
possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem large_fraction_bound {t m c : ℝ} (ht : 0 < t) (hm : 0 < m) (hc : c < t * m ^ 2 / 16) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → m * (2 * e) ≤ ∑ v with t * (2 * e / n) ≤ degree G v, (degree G v : ℝ) →
        c * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  refine large_fraction_of_star_bound (a := 1 / 128) (k := 4 / 128) (by norm_num) (by norm_num) ht hm (by linarith) 0
    fun V E _ _ G S N _ hS => ?_
  refine le_trans (le_of_eq ?_) (star_bound G S N hS)
  ring

end OddCrossing
