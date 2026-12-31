import OddCrossing.MinDegree.Pieces

/-! The lower bound with the constant `1/16` for all graphs whose degrees are almost equal, and for all graphs in terms of the
smallest and the largest degree. Only the vertices in a set `S` are used. Every vertex `u` in `S` is replaced by
`degree G u * τ` pieces, and every piece gets `s` consecutive edges at `u` in a cyclic order. For `s = 2 * q + 1` only the
balanced case of the local form is needed. The other cases are used with a bound for the radicals. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The element `k` steps after `i` in the cyclic order. -/
def rot {d : ℕ} (i : Fin d) (k : ℕ) : Fin d := ⟨(i.val + k) % d, Nat.mod_lt _ i.pos⟩

theorem rot_injective_right {d : ℕ} (i : Fin d) {k l : ℕ} (hk : k < d) (hl : l < d) (h : rot i k = rot i l) : k = l := by
  have h1 : (i.val + k) % d = (i.val + l) % d := congrArg Fin.val h
  have h2 : k ≡ l [MOD d] := Nat.ModEq.add_left_cancel' i.val h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hk hl

theorem rot_injective_left {d : ℕ} {i j : Fin d} (k : ℕ) (h : rot i k = rot j k) : i = j := by
  have h1 : (i.val + k) % d = (j.val + k) % d := congrArg Fin.val h
  have h2 : i.val ≡ j.val [MOD d] := Nat.ModEq.add_right_cancel' k h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 i.isLt j.isLt)

/-- The edges of the double graph at the vertex `u`, with numbers. -/
def edgeAt (G : Graph V E) (u : V) : Fin (degree G u) ≃ {f // dA G f = u} := (Finite.equivFinOfCardEq (card_fiber u)).symm

/-- The pieces: a vertex `u` in `S`, a position in the cyclic order, and the number of a copy. -/
abbrev Piece (G : Graph V E) (S : Finset V) (τ : ℕ) : Type := Σ u : {u : V // u ∈ S}, Fin (degree G u.val) × Fin τ

/-- The edge of an arm. -/
def armEdge (G : Graph V E) (S : Finset V) (τ s : ℕ) (x : Piece G S τ × Fin s) : E × Bool :=
  (edgeAt G x.1.1.val (rot x.1.2.1 x.2.val)).val

theorem card_piece (G : Graph V E) (S : Finset V) (τ : ℕ) : Fintype.card (Piece G S τ) = (∑ u ∈ S, degree G u) * τ := by
  rw [Fintype.card_sigma, sum_mul]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact (sum_subtype S (fun u => Iff.rfl) fun u => degree G u * τ).symm

theorem dA_armEdge (G : Graph V E) (S : Finset V) (τ s : ℕ) (x : Piece G S τ × Fin s) :
    dA G (armEdge G S τ s x) = x.1.1.val := (edgeAt G x.1.1.val (rot x.1.2.1 x.2.val)).property

theorem armEdge_injective (G : Graph V E) {S : Finset V} {τ s : ℕ} (hS : ∀ u ∈ S, s ≤ degree G u) (i : Piece G S τ) :
    Function.Injective fun k => armEdge G S τ s (i, k) := by
  intro k l h
  have h1 := (edgeAt G i.1.val).injective (Subtype.ext h)
  have h2 : s ≤ degree G i.1.val := hS _ i.1.property
  exact Fin.ext (rot_injective_right _ (k.isLt.trans_le h2) (l.isLt.trans_le h2) h1)

theorem card_armEdge (G : Graph V E) (S : Finset V) (τ s : ℕ) (f : E × Bool) : #{x | armEdge G S τ s x = f} ≤ s * τ := by
  have h1 : Set.InjOn (fun x : Piece G S τ × Fin s => (x.2, x.1.2.2)) ({x | armEdge G S τ s x = f} : Finset _) := by
    rintro ⟨⟨⟨u, hu⟩, i, c⟩, k⟩ hx ⟨⟨⟨u', hu'⟩, i', c'⟩, k'⟩ hx' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h2, h3⟩ := h
    subst h2; subst h3
    have h4 := dA_armEdge G S τ s (⟨⟨u, hu⟩, i, c⟩, k)
    have h5 := dA_armEdge G S τ s (⟨⟨u', hu'⟩, i', c⟩, k)
    rw [hx] at h4
    rw [hx'] at h5
    have h6 : u = u' := h4.symm.trans h5
    subst h6
    have h7 : i = i' := rot_injective_left _ ((edgeAt G u).injective (Subtype.ext (hx.trans hx'.symm)))
    rw [h7]
  refine (card_le_card_of_injOn _ (fun x _ => mem_univ _) h1).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The inequality for all numbers of copies. The number `δ` is a bound for the radicals, and `X` is a bound for the number of
pairs of edges of the double graph with first endpoints in `S`. -/
theorem star_inequality (G : Graph V E) {S T : Finset V} {s q X δ : ℕ} (hS : ∀ u ∈ S, s ≤ degree G u)
    (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) (hq' : q < #T)
    (hD : ∀ L : Fin s → Fin s → Prop, IsTournament L →
      finrank (RatFun (Fin s)) (radical (var : Fin s → RatFun (Fin s)) L q (s - q - 1)) ≤ δ)
    (hX : ∀ (D : AdmissibleDrawing G) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2), (∀ x y, x ≠ y → ε x y + ε y x = 1) →
      (∀ x, ε x x = 0) → (∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) →
        independentOddCount D = independentOddCrossingNumber G → #(tailPairs G ρ ε S) ≤ X) (p τ : ℕ) :
    2 * ((p * q : ℤ) * (((s : ℤ) - (q + 1)) * ((∑ u ∈ S, (degree G u : ℤ)) * τ) - (p + 1) * #T) -
      p * ((∑ u ∈ S, (degree G u : ℤ)) * τ * δ)) ≤
      (s * τ) ^ 2 * (X + ∑ v ∈ S, (degree G v : ℤ) * (degree G v - 1)) := by
  have h := arm_bound G hT hq' (fun i : Piece G S τ => i.1.val) (fun i => i.1.property) (armEdge G S τ s)
    (dA_armEdge G S τ s) (armEdge_injective G hS) (card_armEdge G S τ s) p hD hX
  rw [card_piece] at h
  push_cast at h
  exact h

/-! ### The limit for many copies -/

theorem nonpos_of_mul_le {a b : ℝ} (h : ∀ τ : ℕ, 1 ≤ τ → a * τ ≤ b) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  obtain ⟨τ, hτ⟩ := exists_nat_gt (b / a)
  have h1 : b < a * τ := by rwa [div_lt_iff₀ ha, mul_comm] at hτ
  have h2 := h (τ + 1) (Nat.le_add_left 1 τ)
  push_cast at h2
  linarith

/-- The inequality after the choice of `p`. -/
theorem threshold_limit {q B s M n X : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 ≤ M) (hn : 0 < n)
    (h : ∀ p τ : ℕ, 2 * (p * (B * (M * τ)) - p * q * ((p + 1) * n)) ≤ (s * τ) ^ 2 * X) :
    B ^ 2 * M ^ 2 / (2 * q * n) ≤ s ^ 2 * X := by
  have h1 : B ^ 2 * M ^ 2 / (2 * q * n) - s ^ 2 * X ≤ 0 := by
    refine nonpos_of_mul_le (b := B * M) fun τ hτ => ?_
    have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
    set x : ℝ := B * (M * τ) / (2 * q * n) with hx
    have hx0 : 0 ≤ x := by positivity
    have hxn : B * (M * τ) = 2 * q * n * x := by rw [hx]; field_simp
    have h2 := h ⌊x⌋₊ τ
    rw [hxn] at h2
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have h4 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    set p : ℝ := (⌊x⌋₊ : ℝ) with hp
    have h5 : x ^ 2 - x ≤ p * (2 * x - (p + 1)) := by nlinarith
    have h6 : 2 * q * n * (x ^ 2 - x) ≤ 2 * (p * (2 * q * n * x) - p * q * ((p + 1) * n)) := by
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * q * n)
      refine h7.trans (le_of_eq ?_); ring
    have h8 : 2 * q * n * (x ^ 2 - x) = (B ^ 2 * M ^ 2 / (2 * q * n) * τ - B * M) * τ := by
      rw [hx]; field_simp
    have h9 : (B ^ 2 * M ^ 2 / (2 * q * n) * τ - B * M) * τ ≤ (s ^ 2 * X * τ) * τ := by
      rw [← h8]; refine (h6.trans h2).trans (le_of_eq ?_); ring
    have h10 := le_of_mul_le_mul_right h9 (by linarith)
    linarith
  linarith

/-- The other endpoints of the edges at a vertex are different. -/
theorem degree_le_neighbors {S T : Finset V} (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) {v : V} (hv : v ∈ S) : degree G v ≤ #T := by
  have h1 : Function.Injective fun f : {f // dA G f = v} =>
      (⟨dB G f.val, hT _ (by rw [f.property]; exact hv)⟩ : {w : V // w ∈ T}) := by
    intro f g h
    exact Subtype.ext (double_injective _ _ (f.property.trans g.property.symm) (Subtype.mk.inj h))
  have h2 := Nat.card_le_card_of_injective _ h1
  rwa [card_fiber, Nat.card_eq_fintype_card, Fintype.card_coe] at h2

theorem sum_degree_mul_nonneg (S : Finset V) : 0 ≤ ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1) := by
  refine sum_nonneg fun v _ => ?_
  rcases Nat.eq_zero_or_pos (degree G v) with h4 | h4
  · rw [h4]; simp
  · have : (1 : ℝ) ≤ degree G v := by exact_mod_cast h4
    exact mul_nonneg (by linarith) (by linarith)

/-- The lower bound from pieces with `s` arms, if `X` is a bound for the number of pairs and `δ` a bound for the radicals. -/
theorem star_bound_defects_aux (G : Graph V E) {S T : Finset V} {s q X δ : ℕ} (hS : ∀ u ∈ S, s ≤ degree G u)
    (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) (hq : 1 ≤ q) (hs : q + 1 ≤ s) (hδ : (δ : ℝ) ≤ q * (s - (q + 1)))
    (hD : ∀ L : Fin s → Fin s → Prop, IsTournament L →
      finrank (RatFun (Fin s)) (radical (var : Fin s → RatFun (Fin s)) L q (s - q - 1)) ≤ δ)
    (hX : ∀ (D : AdmissibleDrawing G) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2), (∀ x y, x ≠ y → ε x y + ε y x = 1) →
      (∀ x, ε x x = 0) → (∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) →
        independentOddCount D = independentOddCrossingNumber G → #(tailPairs G ρ ε S) ≤ X) :
    ((q : ℝ) * (s - (q + 1)) - δ) ^ 2 / (2 * q * s ^ 2) * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T) ≤
      X + ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1) := by
  have hR := sum_degree_mul_nonneg (G := G) S
  have hI : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with hV | ⟨u, hu⟩
  · rw [hV]; simp
  have hn := degree_le_neighbors hT hu
  have hsu := hS u hu
  have hn' : (0 : ℝ) < #T := by exact_mod_cast (by omega : 0 < #T)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h1 := threshold_limit (q := q) (B := (q : ℝ) * (s - (q + 1)) - δ) (s := s) (M := ∑ u ∈ S, (degree G u : ℝ)) (n := #T)
    (X := X + ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) hq0 (by linarith)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hn' fun p τ => by
      have h2 := star_inequality G (q := q) hS hT (by omega) hD hX p τ
      have h3 : 2 * ((p * q : ℝ) * (((s : ℝ) - (q + 1)) * ((∑ u ∈ S, (degree G u : ℝ)) * τ) - (p + 1) * #T) -
          p * ((∑ u ∈ S, (degree G u : ℝ)) * τ * δ)) ≤
          (s * τ) ^ 2 * (X + ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) := by exact_mod_cast h2
      refine le_trans (le_of_eq ?_) h3
      ring
  have h4 : ((q : ℝ) * (s - (q + 1)) - δ) ^ 2 / (2 * q * s ^ 2) * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T) =
      ((q : ℝ) * (s - (q + 1)) - δ) ^ 2 * (∑ u ∈ S, (degree G u : ℝ)) ^ 2 / (2 * q * #T) / s ^ 2 := by
    field_simp
  rw [h4, div_le_iff₀ (by positivity)]
  linarith

/-- The balanced case: pieces with `2 * q + 1` arms. -/
theorem star_bound_aux (G : Graph V E) {S T : Finset V} {N X : ℕ} (hS : ∀ u ∈ S, N ≤ degree G u)
    (hT : ∀ f, dA G f ∈ S → dB G f ∈ T)
    (hX : ∀ (D : AdmissibleDrawing G) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2), (∀ x y, x ≠ y → ε x y + ε y x = 1) →
      (∀ x, ε x x = 0) → (∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) →
        independentOddCount D = independentOddCrossingNumber G → #(tailPairs G ρ ε S) ≤ X) :
    ((N : ℝ) - 4) / 16 * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T) ≤ X + ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1) := by
  have hR := sum_degree_mul_nonneg (G := G) S
  have hI : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hM : 0 ≤ (∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T := by positivity
  rcases Nat.lt_or_ge N 5 with hN | hN
  · have h1 : ((N : ℝ) - 4) / 16 ≤ 0 := by
      have : (N : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp hN
      linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg h1 hM]
  obtain ⟨q, hq⟩ : ∃ q, q = (N - 1) / 2 := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := star_bound_defects_aux G (s := 2 * q + 1) (q := q) (δ := 0) (fun u hu => le_trans (by omega) (hS u hu)) hT
    (by omega) (by omega) (by push_cast; nlinarith) (by
      intro L hL
      have h2 := detector_iff.mp (detector_balanced (d := 2 * q + 1) (α := q - 1) (by omega)) L hL
      rw [show q - 1 + 1 = q by omega] at h2
      rw [show 2 * q + 1 - q - 1 = q by omega, h2, finrank_bot]) hX
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hM) h1
  have h2 : (N : ℝ) ≤ 2 * q + 2 := by exact_mod_cast (by omega : N ≤ 2 * q + 2)
  push_cast
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : (q : ℝ) * (2 * q + 1 - (q + 1)) - 0 = q ^ 2 := by ring
  rw [h3]
  have h4 : ((q : ℝ) - 1) * (2 * q + 1) ^ 2 ≤ 4 * q ^ 3 := by nlinarith
  have h5 : ((N : ℝ) - 4) * (2 * q * (2 * q + 1) ^ 2) ≤ (2 * (q - 1)) * (2 * q * (2 * q + 1) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * q)]

theorem cast_sum_degree_mul (G : Graph V E) (S : Finset V) :
    ((∑ v ∈ S, degree G v * (degree G v - 1) : ℕ) : ℝ) = ∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl; intro v _
  rcases Nat.eq_zero_or_pos (degree G v) with h4 | h4
  · rw [h4]; simp
  · rw [Nat.cast_mul, Nat.cast_sub h4]; simp

/-- **The lower bound from the stars of the vertices in a set `S`.** All degrees in `S` are at least `N`, and `T` contains all
neighbours of the vertices in `S`. -/
theorem star_bound_of_neighbors (G : Graph V E) {S T : Finset V} {N : ℕ} (hS : ∀ u ∈ S, N ≤ degree G u)
    (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) :
    ((N : ℝ) - 4) / 128 * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T) - (∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) / 4 ≤
      independentOddCrossingNumber G := by
  have h := star_bound_aux G (X := 8 * independentOddCrossingNumber G + ∑ v ∈ S, degree G v * (degree G v - 1)) hS hT
    fun D ρ ε hε hε0 hJ hD => hD ▸ card_tailPairs_le hε hε0 D hJ S
  rw [Nat.cast_add, cast_sum_degree_mul] at h
  push_cast at h
  linarith

/-- **The same for all graphs**, with all vertices as possible neighbours. -/
theorem star_bound (G : Graph V E) (S : Finset V) (N : ℕ) (hS : ∀ u ∈ S, N ≤ degree G u) :
    ((N : ℝ) - 4) / 128 * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / Fintype.card V) -
      (∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) / 4 ≤ independentOddCrossingNumber G := by
  have h := star_bound_of_neighbors G (T := univ) hS fun _ _ => mem_univ _
  rwa [card_univ] at h

/-- **The lower bound if no edge has both endpoints in `S`.** -/
theorem star_bound_independent (G : Graph V E) {S T : Finset V} {N : ℕ} (hS : ∀ u ∈ S, N ≤ degree G u)
    (hT : ∀ f, dA G f ∈ S → dB G f ∈ T) (hST : Disjoint S T) :
    ((N : ℝ) - 4) / 32 * ((∑ u ∈ S, (degree G u : ℝ)) ^ 2 / #T) - (∑ v ∈ S, (degree G v : ℝ) * (degree G v - 1)) / 2 ≤
      independentOddCrossingNumber G := by
  have h := star_bound_aux G (X := 2 * independentOddCrossingNumber G) hS hT fun D ρ ε _ _ hJ hD =>
    hD ▸ card_tailPairs_one D hJ fun f hf => disjoint_right.mp hST (hT f hf)
  push_cast at h
  linarith

/-- The sum of all degrees that are at least `N`. -/
def largeDegreeSum {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (N : ℕ) : ℕ := ∑ u with N ≤ degree G u, degree G u

/-- **The lower bound from the vertices with degree at least `N`**, for all graphs and all `N`. Here `largeDegreeSum G N` is
the sum of all degrees that are at least `N`. -/
theorem threshold_bound (G : Graph V E) (N : ℕ) :
    ((N : ℝ) - 4) / 128 * ((largeDegreeSum G N : ℝ) ^ 2 / Fintype.card V) -
      (∑ v, (degree G v : ℝ) * (degree G v - 1)) / 4 ≤ independentOddCrossingNumber G := by
  have h := star_bound G {u | N ≤ degree G u} N fun u hu => (mem_filter.mp hu).2
  have h1 : ∑ v with N ≤ degree G v, (degree G v : ℝ) * (degree G v - 1) ≤ ∑ v, (degree G v : ℝ) * (degree G v - 1) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => ?_
    simpa using sum_degree_mul_nonneg (G := G) {v}
  have h2 : (largeDegreeSum G N : ℝ) = ∑ u with N ≤ degree G u, (degree G u : ℝ) := by
    unfold largeDegreeSum; rw [Nat.cast_sum]
  rw [h2]
  linarith

/-! ### Graphs with a lower bound for the degrees -/

theorem largeDegreeSum_eq (G : Graph V E) {δ : ℕ} (h : ∀ v, δ ≤ degree G v) : largeDegreeSum G δ = 2 * Fintype.card E := by
  unfold largeDegreeSum
  rw [filter_true_of_mem fun v _ => h v, sum_degree]

/-- **The crossing lemma with the constant `1/16` for the smallest degree `δ` and the largest degree `Δ`.** With the average
degree `d = 2 * e / n`, the first term is `1/16 * (δ / d) * e ^ 3 / n ^ 2`. -/
theorem min_degree_crossing_lemma (G : Graph V E) {δ Δ : ℕ} (h1 : ∀ v, δ ≤ degree G v) (h2 : ∀ v, degree G v ≤ Δ) :
    (δ : ℝ) * Fintype.card E ^ 2 / (32 * Fintype.card V) - 9 / 16 * (Δ * Fintype.card E) ≤ independentOddCrossingNumber G := by
  have h3 := threshold_bound G δ
  rw [largeDegreeSum_eq G h1] at h3
  have h4 : ∑ v, (degree G v : ℝ) = 2 * Fintype.card E := by exact_mod_cast sum_degree G
  have h5 : ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤ Δ * (2 * Fintype.card E) := by
    rw [← h4, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h6 : (degree G v : ℝ) ≤ Δ := by exact_mod_cast h2 v
    have h7 : (0 : ℝ) ≤ degree G v := Nat.cast_nonneg _
    nlinarith
  have h6 : (2 * Fintype.card E : ℝ) ≤ Δ * Fintype.card V := by
    rw [← h4]
    refine (sum_le_sum fun v _ => (by exact_mod_cast h2 v : (degree G v : ℝ) ≤ Δ)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have he : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
  have h7 : (Fintype.card E : ℝ) ^ 2 / Fintype.card V ≤ Δ * Fintype.card E / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h8 | h8
    · rw [h8]; simp only [Nat.cast_zero, div_zero]; positivity
    · rw [div_le_iff₀ (by exact_mod_cast h8)]
      nlinarith
  push_cast at h3
  have h8 : ((δ : ℝ) - 4) / 128 * ((2 * Fintype.card E : ℝ) ^ 2 / Fintype.card V) =
      (δ : ℝ) * Fintype.card E ^ 2 / (32 * Fintype.card V) - ((Fintype.card E : ℝ) ^ 2 / Fintype.card V) / 8 := by
    ring
  rw [h8] at h3
  linarith

end OddCrossing
