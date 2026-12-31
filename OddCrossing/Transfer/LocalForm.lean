import OddCrossing.Transfer.Kernel
import OddCrossing.Defs

/-! The solutions of the local equations at a vertex belong to the radical of the local form. The dimension of the
radical does not grow if the field gets larger. -/

noncomputable section
open Polynomial Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Interpolation

variable {K ι : Type*} [Field K] [Fintype ι]

theorem weight_eq (x : ι → K) (i : ι) : (∏ j ∈ univ.erase i, (x i - x j))⁻¹ ≠ 0 ∨ ¬Function.Injective x := by
  by_cases h : Function.Injective x
  · left
    apply inv_ne_zero
    rw [prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun h' => (mem_erase.mp hj).1 (h h').symm
  · exact Or.inr h

/-- The sum of the weighted values of a polynomial of degree less than `d` is its coefficient at `d - 1`. -/
theorem sum_weight {x : ι → K} (hx : Function.Injective x) {P : K[X]} (hP : Low (Fintype.card ι) P) :
    ∑ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) = P.coeff (Fintype.card ι - 1) := by
  have h := Lagrange.coeff_eq_sum (s := (univ : Finset ι)) (v := x) hx.injOn (P := P) (by
    rw [card_univ]; exact hP.degree_lt)
  rw [card_univ] at h
  rw [h]
  apply sum_congr rfl; intro i _
  rw [div_eq_mul_inv, mul_comm]

/-- Vectors with vanishing moments are weighted values of polynomials of small degree. -/
theorem exists_weighted {x : ι → K} (hx : Function.Injective x) {q : ℕ} (hq : q + 1 ≤ Fintype.card ι) {w : ι → K}
    (hw : ∀ c ≤ q, ∑ i, x i ^ c * w i = 0) : ∃ P : K[X], Low (Fintype.card ι - q - 1) P ∧
      ∀ i, w i = (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) := by
  have h0 : ∀ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ ≠ 0 := fun i => (weight_eq x i).resolve_right (not_not.mpr hx)
  let P : K[X] := Lagrange.interpolate univ x fun i => w i / (∏ j ∈ univ.erase i, (x i - x j))⁻¹
  have hP : ∀ i, w i = (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) := by
    intro i
    rw [Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ i), mul_div_cancel₀ _ (h0 i)]
  have hd : Low (Fintype.card ι) P := by
    have := Lagrange.degree_interpolate_lt (s := (univ : Finset ι)) (v := x)
      (fun i => w i / (∏ j ∈ univ.erase i, (x i - x j))⁻¹) hx.injOn
    rw [card_univ] at this
    exact (degree_lt_iff_coeff_zero P _).mp this
  have key : ∀ c ≤ q + 1, Low (Fintype.card ι - c) P := by
    intro c
    induction c with
    | zero => intro _; exact hd
    | succ c ih =>
      intro hc
      have h1 := ih (by omega)
      intro m hm
      rcases Nat.lt_or_ge m (Fintype.card ι - c) with h2 | h2
      · have h3 : Low (Fintype.card ι) (X ^ c * P) := by
          intro m' hm'
          rw [coeff_X_pow_mul']
          split_ifs
          · exact h1 _ (by omega)
          · rfl
        have h4 := sum_weight hx h3
        have h5 : ∑ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * (X ^ c * P).eval (x i) = 0 := by
          rw [← hw c (by omega)]
          apply sum_congr rfl; intro i _
          rw [hP i, eval_mul, eval_pow, eval_X]; ring
        rw [h5, coeff_X_pow_mul', ite_eq_left (by omega)] at h4
        rw [show m = Fintype.card ι - 1 - c by omega]
        exact h4.symm
      · exact h1 m h2
  exact ⟨P, by have := key (q + 1) le_rfl; rwa [← Nat.sub_sub] at this, hP⟩

end Interpolation

section Form

variable {K ι : Type} [Field K] [Fintype ι]

theorem localForm_expand (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P Q : Fin m → Fin n → K) :
    localForm x L P Q = ∑ a, ∑ b, Q a b * ∑ i, ∑ j, if i ≠ j ∧ L i j then
      nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ (a : ℕ) * x i ^ (b : ℕ)) else 0 := by
  unfold localForm
  simp_rw [mul_sum]
  have h1 : ∀ i j, (if i ≠ j ∧ L i j then
      nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * value Q (x j) (x i) else 0) =
      ∑ a, ∑ b, Q a b * (if i ≠ j ∧ L i j then
        nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ (a : ℕ) * x i ^ (b : ℕ)) else 0) := by
    intro i j
    split_ifs
    · change _ * (∑ a : Fin m, ∑ b : Fin n, Q a b * x j ^ (a : ℕ) * x i ^ (b : ℕ)) = _
      rw [mul_sum]
      apply sum_congr rfl; intro a _
      rw [mul_sum]
      apply sum_congr rfl; intro b _
      ring
    · simp
  simp_rw [h1]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, _ := sum_congr rfl fun i _ => sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, _ := sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, _ := sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

/-- It is enough to test with monomials. -/
theorem mem_radical (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P : Fin m → Fin n → K)
    (h : ∀ a < m, ∀ b < n, (∑ i, ∑ j, if i ≠ j ∧ L i j then
      nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ a * x i ^ b) else 0) = 0) :
    P ∈ radical x L m n := by
  intro Q
  rw [localForm_expand]
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  rw [h a a.isLt b b.isLt, mul_zero]

end Form

namespace Frame

variable {A B E K : Type} [Fintype E] [Field K] {F : Frame A B E K}

/-- The solutions of the local equations are given by elements of the radical. -/
theorem finrank_loc_le (hF : F.Valid) (hJ : ∀ f g, F.J f g = 0 ∨ F.J f g = 1) (i : A)
    (hdeg : F.q + 1 ≤ Nat.card {g // F.a g = i}) :
    finrank K (F.loc i) ≤ finrank K (radical (fun g : {g // F.a g = i} => F.y g.val)
      (fun f g => F.J f.val g.val = 1) F.q (Nat.card {g // F.a g = i} - F.q - 1)) := by
  rw [Nat.card_eq_fintype_card] at hdeg ⊢
  set n := Fintype.card {g // F.a g = i} - F.q - 1 with hn
  let y' : {g // F.a g = i} → K := fun g => F.y g.val
  have hy : Function.Injective y' := fun f g h =>
    Subtype.ext (hF.inj _ _ (f.property.trans g.property.symm) (hF.s_inj h))
  -- the solution that belongs to a polynomial
  let Ψ : (Fin F.q → Fin n → K) →ₗ[K] (E → K[X]) :=
    { toFun := fun P g => if h : F.a g = i then
        ∑ a : Fin F.q, monomial (a : ℕ) (nodeWeight y' ⟨g, h⟩ * ∑ b : Fin n, P a b * F.y g ^ (b : ℕ)) else 0
      map_add' := by
        intro P Q; funext g
        simp only [Pi.add_apply]
        split_ifs
        · rw [← sum_add_distrib]
          apply sum_congr rfl; intro a _
          rw [← map_add, ← mul_add, ← sum_add_distrib]
          congr 2
          exact sum_congr rfl fun b _ => add_mul _ _ _
        · rw [add_zero]
      map_smul' := by
        intro c P; funext g
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rw [smul_sum]
          apply sum_congr rfl; intro a _
          rw [smul_monomial]
          congr 1
          rw [smul_eq_mul, mul_left_comm, mul_sum univ _ c]
          congr 1
          exact sum_congr rfl fun b _ => by rw [smul_eq_mul, mul_assoc]
        · rw [smul_zero] }
  have hΨ : ∀ P g (h : F.a g = i) u, (Ψ P g).eval u = nodeWeight y' ⟨g, h⟩ * value P u (F.y g) := by
    intro P g h u
    change (dite _ _ _ : K[X]).eval u = _
    rw [dite_eq_left h, eval_finsetSum, value, mul_sum]
    apply sum_congr rfl; intro a _
    rw [eval_monomial, mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun b _ => by ring
  refine le_trans (Submodule.finrank_mono (?_ : F.loc i ≤ (radical y' (fun f g => F.J f.val g.val = 1) F.q n).map Ψ))
    (Submodule.finrank_map_le _ _)
  rintro Z ⟨h1, h2, h3, r, h4, h5⟩
  -- the polynomials for the coefficients
  have h6 : ∀ a : ℕ, ∃ P : K[X], Low n P ∧ ∀ g : {g // F.a g = i}, (Z g.val).coeff a = nodeWeight y' g * P.eval (y' g) := by
    intro a
    apply exists_weighted hy hdeg
    intro c hc
    have h7 := congrArg (fun P => coeff P a) (h3 c hc)
    simp only [finsetSum_coeff, coeff_smul, coeff_zero, smul_eq_mul] at h7
    rw [← h7, ← Finset.sum_subtype (univ.filter fun g => F.a g = i) (by simp) (fun g => F.y g ^ c * (Z g).coeff a)]
  choose Pc hP1 hP2 using h6
  let P : Fin F.q → Fin n → K := fun a b => (Pc a).coeff b
  have hZ : Ψ P = Z := by
    funext g
    by_cases h : F.a g = i
    · change dite _ _ _ = _
      rw [dite_eq_left h]
      ext m
      rw [finsetSum_coeff]
      simp only [coeff_monomial]
      by_cases hm : m < F.q
      · rw [sum_eq_single ⟨m, hm⟩]
        · rw [ite_eq_left rfl, hP2 m ⟨g, h⟩, (hP1 m).eval_eq]
        · intro b _ hb
          rw [ite_eq_right fun h' => hb (Fin.ext h')]
        · intro h'; exact absurd (mem_univ _) h'
      · rw [h2 g m (by omega)]
        exact sum_eq_zero fun a _ => ite_eq_right fun h' => hm (by rw [← h']; exact a.isLt)
    · change dite _ _ _ = _
      rw [dite_eq_right h, h1 g h]
  refine ⟨P, ?_, hZ⟩
  apply mem_radical
  intro c hc k hk
  -- the weighted sum of the local equations
  have h7 : ∑ f : {g // F.a g = i}, nodeWeight y' f * (y' f ^ k *
      ((r (c + 1)).eval (y' f) - y' f * (r c).eval (y' f))) = 0 := by
    have h8 : Low (Fintype.card {g // F.a g = i} - 1) (X ^ k * (r (c + 1) - X * r c)) := by
      intro m hm
      rw [coeff_X_pow_mul']
      split_ifs
      · exact (((h4 _).mono (Nat.le_succ _)).sub (h4 _).X_mul) _ (by omega)
      · rfl
    have h9 := sum_weight hy (h8.mono (Nat.sub_le _ _))
    rw [h8 _ le_rfl] at h9
    rw [← h9]
    apply sum_congr rfl; intro f _
    simp only [eval_mul, eval_pow, eval_X, eval_sub]; rfl
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans ?_ h7
  apply sum_congr rfl; intro f _
  rw [h5 f.val f.property c hc, Finset.sum_subtype (univ.filter fun g => F.a g = i) (p := fun g => F.a g = i) (by simp),
    ← sum_neg_distrib, mul_sum, mul_sum]
  apply sum_congr rfl; intro g _
  have h10 : (Z g.val).eval (F.y f.val) = nodeWeight y' g * value P (F.y f.val) (F.y g.val) := by
    rw [← hZ, hΨ P g.val g.property]
  rw [h10]
  by_cases hfg : f = g
  · subst hfg; simp
  · rcases hJ f.val g.val with h11 | h11
    · rw [ite_eq_right (by rw [h11]; exact fun h => zero_ne_one h.2), h11]; ring
    · rw [ite_eq_left ⟨hfg, h11⟩, h11]
      simp only [y']; ring

end Frame

end OddCrossing
