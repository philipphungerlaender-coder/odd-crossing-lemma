import OddCrossing.Form.Derivation
import Mathlib.Algebra.Polynomial.Bivariate

/-! Products and transposes of polynomials in two variables, and sums over the arcs of a tournament. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

section Swap

variable {K : Type*} [Field K]

theorem Low.mul {R : Type*} [CommRing R] {n m : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low m Q) :
    Low (n + m - 1) (P * Q) := by
  intro k hk
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [mem_antidiagonal] at hij
  simp only at hij ⊢
  rcases Nat.lt_or_ge i n with h | h
  · rw [hQ j (by omega), mul_zero]
  · rw [hP i h, zero_mul]

theorem Bi_mul {p q p' q' : ℕ} {P Q : K[X][X]} (hP : P ∈ Bi K p q) (hQ : Q ∈ Bi K p' q') :
    P * Q ∈ Bi K (p + p' - 1) (q + q' - 1) := by
  refine ⟨hP.1.mul hQ.1, fun m => ?_⟩
  rw [coeff_mul]
  exact Low.sum _ fun ij _ => (hP.2 _).mul (hQ.2 _)

/-- The transposed polynomial. -/
def tr (P : K[X][X]) : K[X][X] := Bivariate.swap P

theorem coeff_tr (P : K[X][X]) (m n : ℕ) : ((tr P).coeff m).coeff n = (P.coeff n).coeff m := by
  unfold tr
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, coeff_add, hP, hQ]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial l r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : l = m <;> by_cases h2 : k = n <;> simp [h1, h2, coeff_monomial]

theorem tr_mem {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) : tr P ∈ Bi K q p := by
  constructor
  · intro m hm
    ext n
    rw [coeff_tr, h.2 n m hm, coeff_zero]
  · intro m n hn
    rw [coeff_tr, h.1 n hn, coeff_zero]

theorem at2_X (x y : K) : at2 x y X = x := by rw [← eval_atA, atA_X, eval_C]

theorem at2_CX (x y : K) : at2 x y (C X) = y := by rw [← eval_atA, atA_CX, eval_X]

theorem at2_monomial (x y : K) (m n : ℕ) (r : K) :
    at2 x y (monomial m (monomial n r)) = r * x ^ m * y ^ n := by
  rw [← eval_atA, atA_apply, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_C]
  ring

theorem at2_tr (x y : K) (P : K[X][X]) : at2 x y (tr P) = at2 y x P := by
  unfold tr
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial l r => rw [Bivariate.swap_monomial_monomial, at2_monomial, at2_monomial]; ring

/-! ### The diagonal -/

theorem eval_diag (P : K[X][X]) (x : K) : (P.eval X).eval x = at2 x x P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, eval_add, hP, hQ]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, eval_add, ha, hb]
    | monomial l r =>
      rw [at2_monomial, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_X]; ring

theorem diag_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) : Low (p + q - 1) (P.eval X) := by
  rw [eval_eq_sum_range]
  apply Low.sum
  intro a _
  rcases Nat.lt_or_ge a p with ha | ha
  · have h1 : Low (a + 1) (X ^ a : K[X]) := by
      intro m hm; rw [coeff_X_pow, ite_eq_right (by omega)]
    exact ((h.2 a).mul h1).mono (by omega)
  · rw [h.1 a ha, zero_mul]; exact Low.zero _

/-- Division by `X - Y` lowers both degrees. -/
theorem Bi_div_diag {p q : ℕ} {P Q : K[X][X]} (hP : P ∈ Bi K (p + 1) (q + 1)) (h : P = (X - C X) * Q) :
    Q ∈ Bi K p q := by
  have h1 : ∀ m, Q.coeff m = P.coeff (m + 1) + X * Q.coeff (m + 1) := by
    intro m
    rw [h, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; ring
  constructor
  · have h2 : ∀ N m, Q.natDegree < m + N → p ≤ m → Q.coeff m = 0 := by
      intro N
      induction N with
      | zero => intro m hm _; exact coeff_eq_zero_of_natDegree_lt (by omega)
      | succ N ih =>
        intro m hm hp
        rw [h1 m, hP.1 (m + 1) (by omega), ih (m + 1) (by omega) (by omega)]; simp
    exact fun m hm => h2 (Q.natDegree + 1) m (by omega) hm
  · have h3 : ∀ m n, q + 1 ≤ n → (Q.coeff m).coeff (n - 1) = if m = 0 then 0 else (Q.coeff (m - 1)).coeff n := by
      intro m n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have h4 : (P.coeff m).coeff (n + 1) = 0 := hP.2 m _ hn
      cases m with
      | zero =>
        rw [ite_eq_left rfl]
        rw [h, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, coeff_neg, coeff_X_mul] at h4
        exact neg_eq_zero.mp h4
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
        rw [h, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_mul] at h4
        exact (sub_eq_zero.mp h4).symm
    intro m
    induction m with
    | zero => intro n hn; have := h3 0 (n + 1) (by omega); rwa [Nat.add_sub_cancel, ite_eq_left rfl] at this
    | succ m ih =>
      intro n hn
      have := h3 (m + 1) (n + 1) (by omega)
      rw [Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel] at this
      rw [this]; exact ih (n + 1) (by omega)

/-- A polynomial that vanishes on the diagonal. -/
theorem exists_div_diag {p q : ℕ} {P : K[X][X]} (hP : P ∈ Bi K p q) (h : P.eval X = 0) :
    ∃ Q ∈ Bi K (p - 1) (q - 1), P = (X - C X) * Q := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot X from h)
  refine ⟨Q, ?_, hQ⟩
  rcases Nat.eq_zero_or_pos p with hp | hp
  · have h1 : P = 0 := by ext1 m; exact hP.1 m (by omega)
    have h2 : Q = 0 := by
      rw [h1] at hQ
      exact (mul_eq_zero.mp hQ.symm).resolve_left (X_sub_C_ne_zero _)
    rw [h2]; exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have h1 : P = 0 := by ext1 m; ext1 n; rw [hP.2 m n (by omega), coeff_zero, coeff_zero]
    have h2 : Q = 0 := by
      rw [h1] at hQ
      exact (mul_eq_zero.mp hQ.symm).resolve_left (X_sub_C_ne_zero _)
    rw [h2]; exact Submodule.zero_mem _
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact Bi_div_diag hP hQ

end Swap

section Arcs

variable {K ι : Type} [Field K] [Fintype ι]

/-- The weighted sum over the arcs of a tournament. -/
def arcSum (x : ι → K) (L : ι → ι → Prop) (c : ι → ι → K) : K :=
  ∑ i, ∑ j, if i ≠ j ∧ L i j then nodeWeight x i * nodeWeight x j * c i j else 0

variable {x : ι → K} {L : ι → ι → Prop}

theorem arcSum_congr {c c' : ι → ι → K} (h : ∀ i j, i ≠ j → c i j = c' i j) : arcSum x L c = arcSum x L c' := by
  unfold arcSum
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  split_ifs with h1
  · rw [h i j h1.1]
  · rfl

theorem arcSum_add (c c' : ι → ι → K) : arcSum x L (fun i j => c i j + c' i j) = arcSum x L c + arcSum x L c' := by
  unfold arcSum
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  split_ifs <;> ring

theorem arcSum_mul (r : K) (c : ι → ι → K) : arcSum x L (fun i j => r * c i j) = r * arcSum x L c := by
  unfold arcSum
  rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  split_ifs <;> ring

theorem arcSum_sum {κ : Type*} (s : Finset κ) (c : κ → ι → ι → K) :
    arcSum x L (fun i j => ∑ k ∈ s, c k i j) = ∑ k ∈ s, arcSum x L (c k) := by
  induction s using Finset.induction_on with
  | empty => simp [arcSum]
  | insert k s hk ih =>
    rw [sum_insert hk, ← ih, ← arcSum_add]
    exact arcSum_congr fun i j _ => sum_insert hk

theorem localForm_eq (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P Q : Fin m → Fin n → K) :
    localForm x L P Q = arcSum x L fun i j =>
      (x i - x j) * at2 (x i) (x j) (toPoly m n P) * at2 (x j) (x i) (toPoly m n Q) := by
  unfold localForm arcSum
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  split_ifs
  · beta_reduce; rw [at2_toPoly, at2_toPoly]; unfold value; ring
  · rfl

/-- The sum over all pairs of nodes vanishes if the degree is small. -/
theorem sum_pairs_zero (hx : Function.Injective x) {q : ℕ} {T : K[X][X]} (hT : T ∈ Bi K (Fintype.card ι - 1) q) :
    ∑ i, ∑ j, nodeWeight x i * nodeWeight x j * at2 (x i) (x j) T = 0 := by
  rw [sum_comm]
  apply sum_eq_zero; intro j _
  have h1 : ∀ i, nodeWeight x i * nodeWeight x j * at2 (x i) (x j) T =
      nodeWeight x j * (nodeWeight x i * (atB (x j) T).eval (x i)) := by
    intro i; rw [eval_atB]; ring
  have h2 := sum_weight hx ((atB_low hT (x j)).mono (Nat.sub_le (Fintype.card ι) 1))
  rw [atB_low hT (x j) _ le_rfl] at h2
  rw [sum_congr rfl fun i _ => h1 i, ← mul_sum]
  exact mul_eq_zero_of_right _ h2

variable [CharP K 2]

/-- Sums over the arcs of a tournament do not depend on the tournament if the terms are symmetric. -/
theorem arcSum_symm (hL : IsTournament L) (c : ι → ι → K) (hc : ∀ i j, c i j = c j i) :
    arcSum x L (fun i j => (x i + x j) * c i j) =
      ∑ i, ∑ j, nodeWeight x i * nodeWeight x j * (x i * c i j) + ∑ i, x i * (nodeWeight x i ^ 2 * c i i) := by
  let t : ι → ι → K := fun i j => nodeWeight x i * nodeWeight x j * (x i * c i j)
  have h1 : ∀ i j, t i j = (if i ≠ j ∧ L i j then t i j else 0) + (if j ≠ i ∧ L j i then t i j else 0) +
      if i = j then t i j else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun h'' => h h''.symm
      by_cases h2 : L i j
      · have h3 : ¬L j i := (hL i j h).mp h2
        simp [h, h', h2, h3]
      · have h3 : L j i := by by_contra h4; exact h2 ((hL i j h).mpr h4)
        simp [h, h', h2, h3]
  have h2 : ∑ i, ∑ j, t i j = arcSum x L (fun i j => (x i + x j) * c i j) + ∑ i, x i * (nodeWeight x i ^ 2 * c i i) := by
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h1 i j]
    simp only [sum_add_distrib]
    congr 1
    · rw [sum_comm (f := fun i j => if j ≠ i ∧ L j i then t i j else 0), ← sum_add_distrib]
      unfold arcSum
      apply sum_congr rfl; intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j _
      split_ifs
      · simp only [t]; rw [hc j i]; ring
      · ring
    · apply sum_congr rfl; intro i _
      rw [sum_ite_eq univ i (t i), ite_eq_left (mem_univ i)]
      simp only [t]; ring
  change _ = ∑ i, ∑ j, t i j + _
  rw [h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The same for the values of a symmetric polynomial of small degree. -/
theorem arcSum_poly (hx : Function.Injective x) (hL : IsTournament L) {q : ℕ} {T : K[X][X]}
    (hT : T ∈ Bi K (Fintype.card ι - 2) q) (hN : 2 ≤ Fintype.card ι) (hs : ∀ i j, at2 (x i) (x j) T = at2 (x j) (x i) T) :
    arcSum x L (fun i j => (x i + x j) * at2 (x i) (x j) T) =
      ∑ i, x i * (nodeWeight x i ^ 2 * at2 (x i) (x i) T) := by
  rw [arcSum_symm hL _ hs]
  have h1 := sum_pairs_zero hx (T := X * T) (q := q) (by
    have := X_mul_mem hT
    rwa [show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega] at this)
  simp only [map_mul, at2_X] at h1
  rw [h1, zero_add]

end Arcs

end OddCrossing
