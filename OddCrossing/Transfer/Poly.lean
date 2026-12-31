import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-! Polynomials in one and two variables with bounded degrees. The outer variable belongs to the class `A` of a
bipartite graph, the inner variable to the class `B`. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

section Low

variable {R : Type*} [CommRing R]

/-- The degree of `P` is less than `n`. -/
def Low (n : ℕ) (P : R[X]) : Prop := ∀ m, n ≤ m → P.coeff m = 0

theorem Low.add {n : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low n Q) : Low n (P + Q) := fun m hm => by
  rw [coeff_add, hP m hm, hQ m hm, add_zero]

theorem Low.sub {n : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low n Q) : Low n (P - Q) := fun m hm => by
  rw [coeff_sub, hP m hm, hQ m hm, sub_zero]

theorem Low.neg {n : ℕ} {P : R[X]} (hP : Low n P) : Low n (-P) := fun m hm => by
  rw [coeff_neg, hP m hm, neg_zero]

theorem Low.zero (n : ℕ) : Low n (0 : R[X]) := fun m _ => coeff_zero m

theorem Low.smul {S : Type*} [SMulZeroClass S R] {n : ℕ} (c : S) {P : R[X]} (hP : Low n P) : Low n (c • P) :=
  fun m hm => by rw [coeff_smul, hP m hm, smul_zero]

theorem Low.sum {ι : Type*} {n : ℕ} (s : Finset ι) {P : ι → R[X]} (hP : ∀ i ∈ s, Low n (P i)) :
    Low n (∑ i ∈ s, P i) := fun m hm => by
  rw [finsetSum_coeff]; exact sum_eq_zero fun i hi => hP i hi m hm

theorem Low.mono {n n' : ℕ} (h : n ≤ n') {P : R[X]} (hP : Low n P) : Low n' P := fun m hm => hP m (h.trans hm)

theorem Low.X_mul {n : ℕ} {P : R[X]} (hP : Low n P) : Low (n + 1) (X * P) := by
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_X_mul]; exact hP m (by omega)

theorem Low.C_mul {n : ℕ} (c : R) {P : R[X]} (hP : Low n P) : Low n (C c * P) := fun m hm => by
  rw [coeff_C_mul, hP m hm, mul_zero]

theorem Low.degree_lt {n : ℕ} {P : R[X]} (hP : Low n P) : P.degree < n :=
  (degree_lt_iff_coeff_zero P n).mpr hP

/-- Multiplication by `X` in every step is impossible if the degree stays small. -/
theorem shift_zero {n : ℕ} (S : ℕ → R[X]) (h : ∀ d < n, S (d + 1) = X * S d) (hn : Low n (S n)) :
    ∀ d ≤ n, S d = 0 := by
  have h1 : ∀ d ≤ n, S d = X ^ d * S 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; rw [h d (by omega), ih (by omega), pow_succ]; ring
  have h2 : S 0 = 0 := by
    ext m
    have h3 := hn (n + m) (by omega)
    rw [h1 n le_rfl, add_comm n m, coeff_X_pow_mul] at h3
    rw [h3, coeff_zero]
  intro d hd
  rw [h1 d hd, h2, mul_zero]

/-- The same for multiplication by `C X` in polynomials in two variables. -/
theorem shift_zero' {n : ℕ} (S : ℕ → R[X][X]) (h : ∀ d < n, S (d + 1) = C X * S d)
    (hn : ∀ m, Low n ((S n).coeff m)) : ∀ d ≤ n, S d = 0 := by
  intro d hd
  ext1 m
  rw [coeff_zero]
  exact shift_zero (fun d => (S d).coeff m) (fun d hd => by rw [h d hd, coeff_C_mul]) (hn m) d hd

/-- The exchange lemma in one variable. -/
theorem exists_exchange (p : ℕ) (w : ℕ → R[X]) (hw : ∀ c, Low p (w c)) (Q : AddSubgroup R)
    (hQ : ∀ c m, (w c).coeff m ∈ Q) :
    ∃ w' : ℕ → R[X], (∀ c, Low p (w' c)) ∧ (∀ c m, (w' c).coeff m ∈ Q) ∧
      ∀ c < p, X * w' c - w' (c + 1) = w c := by
  let co : ℕ → ℕ → R := fun c m =>
    if c ≤ m then ∑ k ∈ range (p - c), (w (c + k)).coeff (m + 1 + k)
    else -∑ k ∈ range (m + 1), (w (c - 1 - k)).coeff (m - k)
  let w' : ℕ → R[X] := fun c => ∑ m ∈ range p, monomial m (co c m)
  have hc : ∀ c m, (w' c).coeff m = if m < p then co c m else 0 := by
    intro c m
    simp only [w', finsetSum_coeff, coeff_monomial]
    rw [sum_ite_eq' (range p) m]
    simp only [mem_range]
  have hcoQ : ∀ c m, co c m ∈ Q := by
    intro c m
    simp only [co]
    split_ifs
    · exact Q.sum_mem fun k _ => hQ _ _
    · exact Q.neg_mem (Q.sum_mem fun k _ => hQ _ _)
  refine ⟨w', fun c m hm => by rw [hc, ite_eq_right (by omega)], fun c m => ?_, fun c hcp => ?_⟩
  · rw [hc]; split_ifs
    · exact hcoQ c m
    · exact Q.zero_mem
  ext m
  rw [coeff_sub]
  cases m with
  | zero =>
    rw [coeff_X_mul_zero, hc, ite_eq_left (by omega)]
    simp [co]
  | succ m =>
    rw [coeff_X_mul, hc, hc]
    rcases lt_trichotomy (m + 1) p with h1 | h1 | h1
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      simp only [co]
      by_cases h2 : c ≤ m
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        obtain ⟨n, hn⟩ : ∃ n, p - c = n + 1 := ⟨p - c - 1, by omega⟩
        have hn' : p - (c + 1) = n := by omega
        rw [hn, hn', sum_range_succ']
        have : ∀ k, (w (c + (k + 1))).coeff (m + 1 + (k + 1)) = (w (c + 1 + k)).coeff (m + 1 + 1 + k) := by
          intro k
          rw [show c + (k + 1) = c + 1 + k by omega, show m + 1 + (k + 1) = m + 1 + 1 + k by omega]
        simp only [this, add_zero]
        ring
      · rw [ite_eq_right h2, ite_eq_right (by omega), sum_range_succ' _ (m + 1)]
        have : ∀ k, (w (c + 1 - 1 - (k + 1))).coeff (m + 1 - (k + 1)) = (w (c - 1 - k)).coeff (m - k) := by
          intro k
          rw [show c + 1 - 1 - (k + 1) = c - 1 - k by omega, show m + 1 - (k + 1) = m - k by omega]
        simp only [this]
        rw [show c + 1 - 1 - 0 = c by omega, show m + 1 - 0 = m + 1 by omega]
        ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), hw c (m + 1) (by omega), sub_zero]
      simp only [co]
      rw [ite_eq_left (by omega)]
      exact sum_eq_zero fun k _ => hw _ _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hw c (m + 1) (by omega), sub_zero]

end Low

variable {K : Type*} [Field K]

/-- A polynomial of small degree with many zeros is zero. -/
theorem Low.eq_zero_of_roots {n : ℕ} {P : K[X]} (hP : Low n P) (s : Finset K) (hs : n ≤ s.card)
    (h : ∀ x ∈ s, P.eval x = 0) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_finset_eq_zero s (lt_of_lt_of_le hP.degree_lt (by exact_mod_cast hs)) h

theorem Low.eval_eq {n : ℕ} {P : K[X]} (hP : Low n P) (x : K) :
    P.eval x = ∑ m : Fin n, P.coeff m * x ^ (m : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => P.coeff m * x ^ m) n]
  by_cases h : P = 0
  · simp [h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Polynomial.ext fun m => by rw [hP m (Nat.zero_le _), coeff_zero]) h
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).mpr hP.degree_lt) x

end OddCrossing
