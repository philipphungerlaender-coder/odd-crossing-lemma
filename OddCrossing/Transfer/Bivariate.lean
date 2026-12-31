import OddCrossing.Transfer.Poly

/-! Polynomials in two variables with bounded degrees, their restrictions and their coefficients. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

variable {K : Type*} [Field K]

variable (K) in
/-- The polynomials with degree less than `p` in the outer and less than `q` in the inner variable. -/
def Bi (p q : ℕ) : Submodule K K[X][X] where
  carrier := {P | Low p P ∧ ∀ m, Low q (P.coeff m)}
  zero_mem' := ⟨Low.zero p, fun m => by rw [coeff_zero]; exact Low.zero q⟩
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun m => by rw [coeff_add]; exact (h.2 m).add (h'.2 m)⟩
  smul_mem' := fun c _ h => ⟨h.1.smul c, fun m => by rw [coeff_smul]; exact (h.2 m).smul c⟩

theorem Bi_mono {p p' q q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') : Bi K p q ≤ Bi K p' q' :=
  fun _ h => ⟨h.1.mono hp, fun m => (h.2 m).mono hq⟩

theorem X_mul_mem {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) : X * P ∈ Bi K (p + 1) q := by
  refine ⟨h.1.X_mul, fun m => ?_⟩
  cases m with
  | zero => rw [coeff_X_mul_zero]; exact Low.zero q
  | succ m => rw [coeff_X_mul]; exact h.2 m

theorem CX_mul_mem {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) : C X * P ∈ Bi K p (q + 1) :=
  ⟨h.1.C_mul X, fun m => by rw [coeff_C_mul]; exact (h.2 m).X_mul⟩

/-- The value of the outer variable is `x`. -/
def atA (x : K) : K[X][X] →ₐ[K] K[X] := (aeval (R := K[X]) (C x)).restrictScalars K

/-- The value of the inner variable is `y`. -/
def atB (y : K) : K[X][X] →ₐ[K] K[X] := mapAlgHom (aeval y)

/-- The value at a point. -/
def at2 (x y : K) : K[X][X] →ₐ[K] K := (aeval y).comp (atA x)

theorem atA_apply (x : K) (P : K[X][X]) : atA x P = P.eval (C x) := by
  simp [atA, coe_aeval_eq_eval]

theorem atA_X (x : K) : atA x X = C x := by rw [atA_apply, eval_X]

theorem atA_CX (x : K) : atA x (C X) = X := by rw [atA_apply, eval_C]

theorem atB_X (y : K) : atB y X = X := by simp [atB]

theorem atB_CX (y : K) : atB y (C X) = C y := by simp [atB]

theorem atB_coeff (y : K) (P : K[X][X]) (m : ℕ) : (atB y P).coeff m = (P.coeff m).eval y := by
  simp [atB, coeff_map]

theorem eval_atA (x y : K) (P : K[X][X]) : (atA x P).eval y = at2 x y P := by
  simp [at2, coe_aeval_eq_eval]

theorem eval_atB (x y : K) (P : K[X][X]) : (atB y P).eval x = at2 x y P := by
  have h : ((aeval x : K[X] →ₐ[K] K).comp (atB y)) = at2 x y := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [atB, at2, atA_apply]
    · simp [atB, at2, atA_apply]
  rw [← h]
  simp [coe_aeval_eq_eval]

theorem atA_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (x : K) : Low q (atA x P) := by
  rw [atA_apply, eval_eq_sum_range]
  apply Low.sum
  intro m _
  rw [← C_pow, mul_comm]
  exact (h.2 m).C_mul _

theorem atB_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (y : K) : Low p (atB y P) := by
  intro m hm
  rw [atB_coeff, h.1 m hm, eval_zero]

/-- A polynomial that vanishes on many lines is zero. -/
theorem eq_zero_of_atA {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (s : Finset K) (hs : p ≤ s.card)
    (h0 : ∀ x ∈ s, atA x P = 0) : P = 0 := by
  -- the coefficients of the inner variable
  ext m n
  rw [coeff_zero, coeff_zero]
  -- the polynomial of the coefficients of `X ^ n`
  let Q : K[X] := ∑ m ∈ range p, monomial m ((P.coeff m).coeff n)
  have hQ : ∀ m, Q.coeff m = (P.coeff m).coeff n := by
    intro m
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [sum_ite_eq' (range p) m]
    split_ifs with h1
    · rfl
    · rw [mem_range, not_lt] at h1
      rw [h.1 m h1, coeff_zero]
  have hQ0 : Q = 0 := by
    apply Low.eq_zero_of_roots (n := p) (fun m hm => by rw [hQ, h.1 m hm, coeff_zero]) s hs
    intro x hx
    have h1 := congrArg (fun R => coeff R n) (h0 x hx)
    simp only [coeff_zero] at h1
    rw [atA_apply] at h1
    rw [← h1]
    simp only [Q, eval_finsetSum, eval_monomial]
    by_cases hP : P = 0
    · simp [hP]
    have hp : P.natDegree < p := (natDegree_lt_iff_degree_lt hP).mpr h.1.degree_lt
    rw [eval_eq_sum_range' hp, finsetSum_coeff]
    apply sum_congr rfl; intro m _
    rw [← C_pow, coeff_mul_C]
  rw [← hQ, hQ0, coeff_zero]

theorem eq_zero_of_atB {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (s : Finset K) (hs : q ≤ s.card)
    (h0 : ∀ y ∈ s, atB y P = 0) : P = 0 := by
  ext1 m
  rw [coeff_zero]
  apply (h.2 m).eq_zero_of_roots s hs
  intro y hy
  rw [← atB_coeff, h0 y hy, coeff_zero]

/-! ### Coefficients -/

/-- The polynomial with given coefficients. -/
def toPoly (p q : ℕ) : (Fin p → Fin q → K) →ₗ[K] K[X][X] where
  toFun w := ∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))
  map_add' w w' := by simp only [Pi.add_apply, map_add, sum_add_distrib]
  map_smul' c w := by simp only [Pi.smul_apply, smul_sum, RingHom.id_apply, smul_monomial]

theorem coeff_toPoly {p q : ℕ} (w : Fin p → Fin q → K) (m n : ℕ) :
    ((toPoly p q w).coeff m).coeff n = if h : m < p ∧ n < q then w ⟨m, h.1⟩ ⟨n, h.2⟩ else 0 := by
  change ((∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))).coeff m).coeff n = _
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [sum_eq_single ⟨m, h.1⟩]
    · rw [sum_eq_single ⟨n, h.2⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ n := fun h' => hb (Fin.ext h')
        simp [coeff_monomial, this]
      · intro h'; exact absurd (mem_univ _) h'
    · intro a _ ha
      have : (a : ℕ) ≠ m := fun h' => ha (Fin.ext h')
      simp [this]
    · intro h'; exact absurd (mem_univ _) h'
  · apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro b _
    split_ifs with h1
    · rw [coeff_monomial, ite_eq_right]
      rintro rfl
      exact h ⟨h1 ▸ a.isLt, b.isLt⟩
    · rw [coeff_zero]

theorem toPoly_mem {p q : ℕ} (w : Fin p → Fin q → K) : toPoly p q w ∈ Bi K p q := by
  constructor
  · intro m hm
    ext n
    rw [coeff_toPoly, dite_eq_right (by omega), coeff_zero]
  · intro m n hn
    rw [coeff_toPoly, dite_eq_right (by omega)]

theorem toPoly_injective (p q : ℕ) : Function.Injective (toPoly (K := K) p q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  funext a b
  have h := coeff_toPoly w a b
  rw [hw, dite_eq_left ⟨a.isLt, b.isLt⟩] at h
  simpa using h.symm

theorem Bi_le_range (p q : ℕ) : Bi K p q ≤ LinearMap.range (toPoly (K := K) p q) := by
  intro P hP
  refine ⟨fun a b => (P.coeff a).coeff b, ?_⟩
  ext m n
  rw [coeff_toPoly]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h1 | h1
    · rw [hP.1 m (by omega), coeff_zero]
    · exact (hP.2 m n (by omega)).symm

instance finite_Bi (p q : ℕ) : FiniteDimensional K (Bi K p q) :=
  Submodule.finiteDimensional_of_le (Bi_le_range p q)

theorem at2_toPoly {p q : ℕ} (w : Fin p → Fin q → K) (x y : K) :
    at2 x y (toPoly p q w) = ∑ a, ∑ b, w a b * x ^ (a : ℕ) * y ^ (b : ℕ) := by
  change at2 x y (∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))) = _
  rw [map_sum]
  apply sum_congr rfl; intro a _
  rw [map_sum]
  apply sum_congr rfl; intro b _
  rw [← eval_atA, atA_apply, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_C]
  ring

/-! ### The exchange lemma -/

/-- The combination `(X - x) (Y - y)` of shifts of a family of polynomials. -/
def ex (W : ℕ → ℕ → K[X][X]) (c d : ℕ) : K[X][X] :=
  W (c + 1) (d + 1) - C X * W (c + 1) d - X * W c (d + 1) + X * (C X * W c d)

theorem ex_mem {p q : ℕ} {W : ℕ → ℕ → K[X][X]} (hW : ∀ c d, W c d ∈ Bi K p q) (c d : ℕ) :
    ex W c d ∈ Bi K (p + 1) (q + 1) := by
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
  · exact Bi_mono (Nat.le_succ p) (Nat.le_succ q) (hW _ _)
  · exact Bi_mono (Nat.le_succ p) le_rfl (CX_mul_mem (hW _ _))
  · exact Bi_mono le_rfl (Nat.le_succ q) (X_mul_mem (hW _ _))
  · exact X_mul_mem (CX_mul_mem (hW _ _))

/-- The combinations determine the family. -/
theorem ex_injective {p q : ℕ} {W : ℕ → ℕ → K[X][X]} (hW : ∀ c d, W c d ∈ Bi K p q)
    (h : ∀ c < p, ∀ d < q, ex W c d = 0) : ∀ c ≤ p, ∀ d ≤ q, W c d = 0 := by
  have h1 : ∀ c < p, ∀ d ≤ q, W (c + 1) d - X * W c d = 0 := by
    intro c hc
    apply shift_zero' (fun d => W (c + 1) d - X * W c d)
    · intro d hd
      have := h c hc d hd
      unfold ex at this
      linear_combination this
    · intro m
      rw [coeff_sub]
      exact ((hW _ _).2 m).sub ((X_mul_mem (hW _ _)).2 m)
  intro c hc d hd
  exact shift_zero (fun c => W c d) (fun c hc => sub_eq_zero.mp (h1 c hc d hd)) (hW p d).1 c hc

end OddCrossing
