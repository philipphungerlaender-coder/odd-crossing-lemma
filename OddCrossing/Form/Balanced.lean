import OddCrossing.Form.Symmetric

/-! The local form is not degenerate if the two degrees differ by at most one, or if one of them is zero. For a difference of at most one
this is a theorem of Schaefer and Štefankovič (arXiv:2611.21516, Theorem 3), and the proof here is a shorter version of theirs: the steps
are their Lemmas 6.1, 8.1 and 6.4. Testing with transposed polynomials replaces their Lemmas 6.2 and 6.3 (the decomposition into
symmetric polynomials). -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

variable {K ι : Type} [Field K] [Fintype ι] {x : ι → K} {L : ι → ι → Prop}

/-- The local form for polynomials. -/
def polyForm (x : ι → K) (L : ι → ι → Prop) (F G : K[X][X]) : K :=
  arcSum x L fun i j => (x i - x j) * at2 (x i) (x j) F * at2 (x j) (x i) G

theorem mem_radical_iff {m n : ℕ} (P : Fin m → Fin n → K) :
    P ∈ radical x L m n ↔ ∀ G ∈ Bi K m n, polyForm x L (toPoly m n P) G = 0 := by
  constructor
  · intro h G hG
    obtain ⟨Q, rfl⟩ := Bi_le_range m n hG
    rw [polyForm, ← localForm_eq]; exact h Q
  · intro h Q
    rw [localForm_eq]; exact h _ (toPoly_mem Q)

/-- The sum of squares that belongs to a polynomial. -/
def phi (x : ι → K) (L : ι → ι → Prop) (Q : K[X][X]) : K :=
  arcSum x L fun i j => x j * ((x i - x j) * at2 (x i) (x j) Q) ^ 2

variable [CharP K 2] (hder : ∀ v : ι → K, ∃ D : K → K, IsDer D ∧ ∀ i, D (x i) = v i) (hx : Function.Injective x)
include hder hx

/-- A polynomial that is orthogonal to itself is divisible by `X - Y`. -/
theorem exists_div (hL : IsTournament L) {m n : ℕ} {F : K[X][X]} (hF : F ∈ Bi K m n)
    (hN : m + n + 1 ≤ Fintype.card ι) (hN2 : 2 ≤ Fintype.card ι) (h : polyForm x L F F = 0) :
    ∃ Q ∈ Bi K (m - 1) (n - 1), F = (X - C X) * Q := by
  have h1 := arcSum_poly hx hL (T := F * tr F) (q := n + m - 1) (Bi_mono (by omega) le_rfl (Bi_mul hF (tr_mem hF))) hN2
    (by intro i j; simp only [map_mul, at2_tr]; ring)
  have h2 : ∑ i, x i * (nodeWeight x i * at2 (x i) (x i) F) ^ 2 = 0 := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · apply sum_congr rfl; intro i _
      simp only [map_mul, at2_tr]; ring
    · apply arcSum_congr; intro i j _
      simp only [map_mul, at2_tr, CharTwo.sub_eq_add]; ring
  have h3 : ∀ p, at2 (x p) (x p) F = 0 := by
    intro p
    obtain ⟨D, hD, hv⟩ := hder fun i => if i = p then 1 else 0
    have h4 := congrArg D h2
    rw [hD.zero, hD.sum] at h4
    have h5 : ∀ i, D (x i * (nodeWeight x i * at2 (x i) (x i) F) ^ 2) =
        if i = p then (nodeWeight x i * at2 (x i) (x i) F) ^ 2 else 0 := by
      intro i
      rw [mul_comm, hD.sq_mul, hv]
      split_ifs <;> ring
    rw [sum_congr rfl fun i _ => h5 i, sum_ite_eq' univ p, ite_eq_left (mem_univ p)] at h4
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)).resolve_left (nodeWeight_ne_zero hx p)
  apply exists_div_diag hF
  apply Low.eq_zero_of_roots (n := Fintype.card ι) ((diag_low hF).mono (by omega)) (univ.image x)
  · rw [card_image_of_injective _ hx, card_univ]
  · intro u hu
    obtain ⟨p, _, rfl⟩ := mem_image.mp hu
    rw [eval_diag]; exact h3 p

/-- If the sum of squares vanishes, then the polynomial is orthogonal to all polynomials with small degrees. -/
theorem phi_root {Q : K[X][X]} (h : phi x L Q = 0) {m n : ℕ} (hm : 2 * m ≤ Fintype.card ι + 1)
    (hn : 2 * n ≤ Fintype.card ι) {G : K[X][X]} (hG : G ∈ Bi K m n) : polyForm x L Q G = 0 := by
  obtain ⟨w, rfl⟩ := Bi_le_range m n hG
  have h1 : ∀ (b : Fin m) (a : Fin n), arcSum x L (fun i j =>
      (x i ^ (a : ℕ) * x j ^ (b : ℕ)) * ((x i - x j) * at2 (x i) (x j) Q)) = 0 := by
    intro b a
    refine Eq.trans ?_ (arc_root hder hx (fun i j => i ≠ j ∧ L i j) (fun i j => (x i - x j) * at2 (x i) (x j) Q) ?_
      (a := a) (b := b) (by have := a.isLt; omega) (by have := b.isLt; omega))
    · unfold arcSum
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      split_ifs <;> ring
    · refine Eq.trans ?_ h
      unfold phi arcSum
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      split_ifs <;> ring
  have h2 : polyForm x L Q (toPoly m n w) = arcSum x L fun i j => ∑ b : Fin m, ∑ a : Fin n,
      w b a * ((x i ^ (a : ℕ) * x j ^ (b : ℕ)) * ((x i - x j) * at2 (x i) (x j) Q)) := by
    apply arcSum_congr; intro i j _
    rw [at2_toPoly, mul_sum]
    apply sum_congr rfl; intro b _
    rw [mul_sum]
    apply sum_congr rfl; intro a _
    ring
  rw [h2, arcSum_sum]
  apply sum_eq_zero; intro b _
  rw [arcSum_sum]
  apply sum_eq_zero; intro a _
  rw [arcSum_mul, h1, mul_zero]

/-- The sum of squares does not vanish for polynomials with small degrees. -/
theorem phi_zero (hL : IsTournament L) (hN2 : 2 ≤ Fintype.card ι) : ∀ (k l : ℕ) (Q : K[X][X]), Q ∈ Bi K k l →
    2 * k ≤ Fintype.card ι + 1 → 2 * l ≤ Fintype.card ι → k + l + 1 ≤ Fintype.card ι → phi x L Q = 0 → Q = 0 := by
  intro k
  induction k with
  | zero => intro l Q hQ _ _ _ _; ext1 m; exact hQ.1 m (Nat.zero_le m)
  | succ k ih =>
    intro l Q hQ hk hl hkl h
    obtain ⟨R, hR, rfl⟩ := exists_div hder hx hL hQ hkl hN2 (phi_root hder hx h hk hl hQ)
    rw [Nat.add_sub_cancel] at hR
    have h1 : R = 0 := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0; ext1 m; ext1 n; exact hR.2 m n (Nat.zero_le n)
      apply ih (l - 1) R hR (by omega) (by omega) (by omega)
      have h2 : X * tr R ∈ Bi K l k := by
        have := X_mul_mem (tr_mem hR)
        rwa [Nat.sub_add_cancel h0] at this
      refine Eq.trans ?_ (phi_root hder hx h (by omega) (by omega) h2)
      apply arcSum_congr; intro i j _
      simp only [map_mul, map_sub, at2_X, at2_CX, at2_tr]; ring
    rw [h1, mul_zero]

/-- Balanced degrees. -/
theorem radical_balanced (hL : IsTournament L) {α β : ℕ} (h1 : β ≤ α) (h2 : α ≤ β + 1)
    (hN : Fintype.card ι = α + β + 3) : radical x L (α + 1) (β + 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro P hP
  rw [mem_radical_iff] at hP
  apply toPoly_injective
  rw [map_zero]
  have hF := toPoly_mem P
  obtain ⟨h, hh, hFh⟩ := exists_div hder hx hL hF (by omega) (by omega) (hP _ hF)
  simp only [Nat.add_sub_cancel] at hh
  have h3 : h = 0 := by
    apply phi_zero hder hx hL (by omega) α β h hh (by omega) (by omega) (by omega)
    refine Eq.trans ?_ (hP (X * tr h) (Bi_mono (by omega) (by omega) (X_mul_mem (tr_mem hh))))
    apply arcSum_congr; intro i j _
    rw [hFh]
    simp only [map_mul, map_sub, at2_X, at2_CX, at2_tr]; ring
  rw [hFh, h3, mul_zero]

/-- Degree zero in the second variable. -/
theorem radical_zero (hL : IsTournament L) {α : ℕ} (hN : Fintype.card ι = α + 3) : radical x L (α + 1) 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro P hP
  rw [mem_radical_iff] at hP
  apply toPoly_injective
  rw [map_zero]
  have hF := toPoly_mem P
  obtain ⟨h, hh, hFh⟩ := exists_div hder hx hL hF (by omega) (by omega) (hP _ hF)
  have h3 : h = 0 := by ext1 m; ext1 n; exact hh.2 m n (Nat.zero_le n)
  rw [hFh, h3, mul_zero]

end OddCrossing
