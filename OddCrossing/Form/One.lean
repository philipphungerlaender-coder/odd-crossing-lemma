import OddCrossing.Form.Balanced
import OddCrossing.Transfer.BaseChange

/-! The local form is not degenerate if one of the degrees is one. -/

noncomputable section
open Polynomial Finset Module
open scoped Classical BigOperators

namespace OddCrossing

variable {K ι : Type} [Field K] [Fintype ι] {L : ι → ι → Prop}

/-- The case of degree zero in terms of vectors. -/
theorem vector_zero {y : ι → K} (hy : Function.Injective y) {α : ℕ} (hN : Fintype.card ι = α + 3)
    (hr : radical y L (α + 1) 1 = ⊥) {c : ι → K} (h0 : ∑ i, c i = 0) (h1 : ∑ i, y i * c i = 0)
    (h : ∀ d : ι → K, ∑ i, d i = 0 → ∑ i, y i * d i = 0 →
      ∑ i, ∑ j, (if i ≠ j ∧ L i j then (y i - y j) * c i * d j else 0) = 0) : c = 0 := by
  obtain ⟨P, hP, hc⟩ := exists_weighted hy (q := 1) (by omega) (w := c) (by
    intro k hk
    interval_cases k
    · simpa using h0
    · simpa using h1)
  have hP' : Low (α + 1) P := by rwa [hN] at hP
  let P' : Fin (α + 1) → Fin 1 → K := fun a _ => P.coeff a
  have h2 : ∀ (Q : Fin (α + 1) → Fin 1 → K) u v, value Q u v = ∑ a, Q a 0 * u ^ (a : ℕ) := by
    intro Q u v; simp [value]
  have h3 : P' ∈ radical y L (α + 1) 1 := by
    intro Q
    let q : K[X] := ∑ a : Fin (α + 1), monomial (a : ℕ) (Q a 0)
    have hq : Low (α + 1) q := by
      intro m hm
      rw [finsetSum_coeff]
      apply sum_eq_zero; intro a _
      rw [coeff_monomial, ite_eq_right]
      have := a.isLt; omega
    have hqe : ∀ u, q.eval u = ∑ a : Fin (α + 1), Q a 0 * u ^ (a : ℕ) := by
      intro u; simp only [q, eval_finsetSum, eval_monomial]
    have hm : ∀ k ≤ 1, ∑ i, nodeWeight y i * (y i ^ k * q.eval (y i)) = 0 := by
      intro k hk
      have h4 : Low (Fintype.card ι - 1) (X ^ k * q) := by
        intro m hm
        rw [coeff_X_pow_mul']
        split_ifs
        · exact hq _ (by omega)
        · rfl
      have h5 := sum_weight hy (h4.mono (Nat.sub_le _ _))
      rw [h4 _ le_rfl] at h5
      refine Eq.trans ?_ h5
      apply sum_congr rfl; intro i _
      rw [eval_mul, eval_pow, eval_X]; rfl
    refine Eq.trans ?_ (h (fun j => nodeWeight y j * q.eval (y j)) (by simpa using hm 0 (by omega))
      (by refine Eq.trans ?_ (hm 1 le_rfl); apply sum_congr rfl; intro i _; ring))
    unfold localForm
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs
    · rw [h2, h2, hc i, hqe, hP'.eval_eq]
      change nodeWeight y i * _ * _ * _ * _ = _ * (nodeWeight y i * _) * _
      ring
    · rfl
  rw [hr, Submodule.mem_bot] at h3
  have h4 : P = 0 := by
    ext m
    rcases Nat.lt_or_ge m (α + 1) with hm | hm
    · exact congrFun (congrFun h3 ⟨m, hm⟩) 0
    · rw [hP' m hm, coeff_zero]
  funext i
  rw [hc i, h4, eval_zero, mul_zero]; rfl

variable [CharP K 2] {x : ι → K} (hder : ∀ v : ι → K, ∃ D : K → K, IsDer D ∧ ∀ i, D (x i) = v i)
  (hx : Function.Injective x)
include hder hx

/-- The case of degree zero for the squares of the nodes. -/
theorem radical_zero_sq (hL : IsTournament L) {α : ℕ} (hN : Fintype.card ι = α + 3) :
    radical (fun i => x i ^ 2) L (α + 1) 1 = ⊥ := by
  have h := @finrank_radical_le K K ι _ _ _ (frobenius K 2).toAlgebra x L (α + 1) 1
  rw [radical_zero hder hx hL hN, finrank_bot] at h
  exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h)

/-- Degree one in the second variable. -/
theorem radical_one (hL : IsTournament L) {α : ℕ} (hN : Fintype.card ι = α + 4) :
    radical x L (α + 1) 2 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro P hP
  rw [mem_radical_iff] at hP
  apply toPoly_injective
  rw [map_zero]
  have hF := toPoly_mem P
  obtain ⟨h, hh, hFh⟩ := exists_div hder hx hL hF (by omega) (by omega) (hP _ hF)
  rw [Nat.add_sub_cancel] at hh
  change h ∈ Bi K α 1 at hh
  -- `h` depends only on the first variable
  let H : K[X] := atB 0 h
  have hH : Low α H := atB_low hh 0
  have hHe : ∀ u v, at2 u v h = H.eval u := by
    intro u v
    rw [eval_atB]
    obtain ⟨w, rfl⟩ := Bi_le_range α 1 hh
    rw [at2_toPoly, at2_toPoly]
    simp
  let c : ι → K := fun i => nodeWeight x i * H.eval (x i)
  have hm : ∀ k ≤ 3, ∑ i, x i ^ k * c i = 0 := by
    intro k hk
    have h4 : Low (Fintype.card ι - 1) (X ^ k * H) := by
      intro m hm
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hH _ (by omega)
      · rfl
    have h5 := sum_weight hx (h4.mono (Nat.sub_le _ _))
    rw [h4 _ le_rfl] at h5
    refine Eq.trans ?_ h5
    apply sum_congr rfl; intro i _
    rw [eval_mul, eval_pow, eval_X]
    change _ * (nodeWeight x i * _) = nodeWeight x i * _
    ring
  -- the two vectors are orthogonal to a hyperplane
  have horth : ∀ b ≤ 1, ∀ d : ι → K, (∀ k ≤ 2, ∑ i, x i ^ k * d i = 0) →
      ∑ i, ∑ j, (if i ≠ j ∧ L i j then (x i ^ 2 - x j ^ 2) * (x i ^ b * c i) * d j else 0) = 0 := by
    intro b hb d hd
    obtain ⟨g, hg, hdg⟩ := exists_weighted hx (q := 2) (by omega) hd
    have hg' : Low (α + 1) g := by rwa [hN] at hg
    let w : Fin (α + 1) → Fin 2 → K := fun a b' => if (b' : ℕ) = b then g.coeff a else 0
    have hw : ∀ u v, at2 u v (toPoly (α + 1) 2 w) = g.eval u * v ^ b := by
      intro u v
      rw [at2_toPoly, hg'.eval_eq, sum_mul]
      apply sum_congr rfl; intro a _
      rw [sum_eq_single (⟨b, by omega⟩ : Fin 2)]
      · simp [w]
      · intro b' _ hb'
        have : (b' : ℕ) ≠ b := fun h' => hb' (Fin.ext h')
        simp [w, this]
      · intro h'; exact absurd (mem_univ _) h'
    refine Eq.trans ?_ (hP _ (toPoly_mem w))
    unfold polyForm arcSum
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs
    · beta_reduce
      rw [hw, hFh, map_mul, map_sub, at2_X, at2_CX, hHe, hdg j]
      change (x i ^ 2 - x j ^ 2) * (x i ^ b * (nodeWeight x i * _)) * (nodeWeight x j * _) = _
      have h2 : x i ^ 2 - x j ^ 2 = (x i - x j) ^ 2 := by
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]
      rw [h2]; ring
    · rfl
  -- the form is not degenerate on the vectors with two moments zero
  have hy : Function.Injective fun i => x i ^ 2 := fun i j hij => hx (CharTwo.sq_injective hij)
  have key : ∀ v : ι → K, ∑ i, v i = 0 → ∑ i, x i ^ 2 * v i = 0 → (∀ d : ι → K, ∑ i, d i = 0 → ∑ i, x i ^ 2 * d i = 0 →
      ∑ i, ∑ j, (if i ≠ j ∧ L i j then (x i ^ 2 - x j ^ 2) * v i * d j else 0) = 0) → v = 0 :=
    fun v h0 h1 h2 => vector_zero hy (α := α + 1) hN (radical_zero_sq hder hx hL (α := α + 1) hN) h0 h1 h2
  let Ω : (ι → K) → (ι → K) → K := fun v d =>
    ∑ i, ∑ j, (if i ≠ j ∧ L i j then (x i ^ 2 - x j ^ 2) * v i * d j else 0)
  have hΩ : ∀ (r s : K) (v v' d : ι → K), Ω (fun i => r * v i + s * v' i) d = r * Ω v d + s * Ω v' d := by
    intro r s v v' d
    simp only [Ω, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> ring
  have hΩ' : ∀ (r : K) (v d d' : ι → K), Ω v (fun i => d i + r * d' i) = Ω v d + r * Ω v d' := by
    intro r v d d'
    simp only [Ω, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> ring
  have hc0 : c = 0 := by
    by_cases hd : ∀ d : ι → K, ∑ i, d i = 0 → ∑ i, x i ^ 2 * d i = 0 → ∑ i, x i * d i = 0
    · apply key c (by simpa using hm 0 (by omega)) (hm 2 (by omega))
      intro d h0 h2
      have := horth 0 (by omega) d (by
        intro k hk
        interval_cases k
        · simpa using h0
        · simpa using hd d h0 h2
        · exact h2)
      simpa using this
    · push Not at hd
      obtain ⟨d₀, h0, h2, h1⟩ := hd
      let l := ∑ i, x i * d₀ i
      let s := Ω c d₀
      let t := Ω (fun i => x i * c i) d₀
      have h3 : (fun i => t * c i + s * (x i * c i)) = 0 := by
        apply key
        · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          have e0 := hm 0 (by omega)
          have e1 := hm 1 (by omega)
          simp only [pow_zero, one_mul, pow_one] at e0 e1
          rw [e0, e1]; ring
        · have e2 := hm 2 (by omega)
          have e3 := hm 3 (by omega)
          have : ∀ i, x i ^ 2 * (t * c i + s * (x i * c i)) = t * (x i ^ 2 * c i) + s * (x i ^ 3 * c i) := by
            intro i; ring
          rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, ← mul_sum, e2, e3]; ring
        · intro d e0 e2
          change Ω (fun i => t * c i + s * (x i * c i)) d = 0
          -- split `d`
          let r := (∑ i, x i * d i) / l
          let d' : ι → K := fun i => d i - r * d₀ i
          have hl : l ≠ 0 := h1
          have e3 : ∀ k ≤ 2, ∑ i, x i ^ k * d' i = 0 := by
            intro k hk
            have : ∀ i, x i ^ k * d' i = x i ^ k * d i - r * (x i ^ k * d₀ i) := by intro i; simp only [d']; ring
            rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum]
            interval_cases k
            · simp only [pow_zero, one_mul]; rw [e0, h0]; ring
            · simp only [pow_one]
              change _ - (∑ i, x i * d i) / l * l = 0
              rw [div_mul_cancel₀ _ hl, sub_self]
            · rw [e2, h2]; ring
          have e4 : d = fun i => d' i + r * d₀ i := by funext i; simp only [d']; ring
          have e5 : Ω c d' = 0 := by simpa [Ω] using horth 0 (by omega) d' e3
          have e6 : Ω (fun i => x i * c i) d' = 0 := by simpa [Ω] using horth 1 le_rfl d' e3
          rw [hΩ, e4, hΩ', hΩ', e5, e6]
          change t * (0 + r * s) + s * (0 + r * t) = 0
          linear_combination (r * s * t) * (CharTwo.two_eq_zero : (2 : K) = 0)
      -- the vector `c` has at most one entry
      by_contra hne
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      have h4 : ∀ i, (t + s * x i) * c i = 0 := by
        intro i
        have := congrFun h3 i
        simp only [Pi.zero_apply] at this
        linear_combination this
      have h5 : t + s * x i₀ = 0 := (mul_eq_zero.mp (h4 i₀)).resolve_right hi₀
      by_cases hs : s = 0
      · -- then `c` is orthogonal to all vectors
        apply hne
        apply key c (by simpa using hm 0 (by omega)) (hm 2 (by omega))
        intro d e0 e2
        change Ω c d = 0
        let r := (∑ i, x i * d i) / l
        let d' : ι → K := fun i => d i - r * d₀ i
        have hl : l ≠ 0 := h1
        have e3 : ∀ k ≤ 2, ∑ i, x i ^ k * d' i = 0 := by
          intro k hk
          have : ∀ i, x i ^ k * d' i = x i ^ k * d i - r * (x i ^ k * d₀ i) := by intro i; simp only [d']; ring
          rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum]
          interval_cases k
          · simp only [pow_zero, one_mul]; rw [e0, h0]; ring
          · simp only [pow_one]
            change _ - (∑ i, x i * d i) / l * l = 0
            rw [div_mul_cancel₀ _ hl, sub_self]
          · rw [e2, h2]; ring
        have e4 : d = fun i => d' i + r * d₀ i := by funext i; simp only [d']; ring
        have e5 : Ω c d' = 0 := by simpa [Ω] using horth 0 (by omega) d' e3
        rw [e4, hΩ', e5]
        change 0 + r * s = 0
        rw [hs]; ring
      · have h6 := hm 0 (by omega)
        rw [sum_eq_single i₀] at h6
        · apply hi₀; simpa using h6
        · intro i _ hi
          have h7 : t + s * x i ≠ 0 := by
            intro h8
            have h9 : s * (x i - x i₀) = 0 := by linear_combination h8 - h5
            exact hi (hx (sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_left hs)))
          rw [(mul_eq_zero.mp (h4 i)).resolve_left h7, mul_zero]
        · intro h'; exact absurd (mem_univ _) h'
  -- so `h` is zero
  have hH0 : H = 0 := by
    apply Low.eq_zero_of_roots (n := Fintype.card ι) (hH.mono (by omega)) (univ.image x)
    · rw [card_image_of_injective _ hx, card_univ]
    · intro u hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact (mul_eq_zero.mp (congrFun hc0 i)).resolve_left (nodeWeight_ne_zero hx i)
  have hh0 : h = 0 := by
    ext m n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h5 := atB_coeff 0 h m
      rw [show atB 0 h = 0 from hH0, coeff_zero] at h5
      rw [coeff_zero_eq_eval_zero, ← h5, coeff_zero, coeff_zero]
    · rw [hh.2 m n hn, coeff_zero, coeff_zero]
  rw [hFh, hh0, mul_zero]

end OddCrossing
