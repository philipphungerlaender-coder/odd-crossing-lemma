import OddCrossing.Transfer.LocalForm
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Derivations of the field of rational functions over the field with two elements, the derivatives of the weights,
and the square root of a quadratic relation between the arcs. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

/-- An additive map with the product rule. -/
structure IsDer {K : Type*} [CommRing K] (D : K → K) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = D x * y + x * D y

namespace IsDer

section Ring

variable {K : Type*} [CommRing K] {D : K → K} (hD : IsDer D)
include hD

theorem zero : D 0 = 0 := by simpa using hD.add 0 0

theorem one : D 1 = 0 := by simpa using hD.mul 1 1

theorem sum {ι : Type*} (s : Finset ι) (f : ι → K) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hD.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, hD.add, ih]

theorem pow (x : K) (n : ℕ) : D (x ^ n) = n * x ^ (n - 1) * D x := by
  induction n with
  | zero => simp [hD.one]
  | succ n ih =>
    rw [pow_succ, hD.mul, ih]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; push_cast; ring

theorem sq [CharP K 2] (x : K) : D (x ^ 2) = 0 := by
  rw [hD.pow, Nat.cast_ofNat, CharTwo.two_eq_zero]; ring

/-- Squares are constants. -/
theorem sq_mul [CharP K 2] (x y : K) : D (x ^ 2 * y) = x ^ 2 * D y := by
  rw [hD.mul, hD.sq, zero_mul, zero_add]

end Ring

section Field

variable {K : Type*} [Field K] {D : K → K} (hD : IsDer D)
include hD

theorem prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, D (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp [hD.one]
  | insert i s hi ih =>
    have h1 := hf i (mem_insert_self i s)
    rw [prod_insert hi, sum_insert hi, hD.mul, ih fun j hj => hf j (mem_insert_of_mem hj)]
    field_simp

theorem inv (x : K) : D x⁻¹ = -(x⁻¹ ^ 2 * D x) := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, hD.zero]; simp
  · have h := hD.mul x x⁻¹
    rw [mul_inv_cancel₀ hx, hD.one] at h
    field_simp at h ⊢
    linear_combination -h

end Field

end IsDer

section Existence

variable {ι : Type}

instance : CharP (RatFun ι) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFun ι)).injective 2

theorem var_injective : Function.Injective (var : ι → RatFun ι) :=
  (IsFractionRing.injective (MvPolynomial ι (ZMod 2)) (RatFun ι)).comp MvPolynomial.X_injective

/-- There is a derivation with given values at the variables. -/
theorem exists_der (v : ι → RatFun ι) : ∃ D : RatFun ι → RatFun ι, IsDer D ∧ ∀ i, D (var i) = v i := by
  let R := MvPolynomial ι (ZMod 2)
  let K := RatFun ι
  let φ : R →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom (algebraMap (ZMod 2) (TrivSqZeroExt K K))
    fun i => TrivSqZeroExt.inl (var i) + TrivSqZeroExt.inr (v i)
  let π : TrivSqZeroExt K K →+* K := (TrivSqZeroExt.fstHom K K K : TrivSqZeroExt K K →ₐ[K] K)
  have h1 : π.comp φ = algebraMap R K := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((π.comp φ).comp MvPolynomial.C) ((algebraMap R K).comp MvPolynomial.C)) r
    · intro i
      simp [π, φ, var]
      rfl
  have h2 : ∀ y : nonZeroDivisors R, IsUnit (φ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    have h3 : (φ y).fst = algebraMap R K y := RingHom.congr_fun h1 y
    rw [h3]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property
  let ψ : K →+* TrivSqZeroExt K K := IsLocalization.lift h2
  have h3 : ∀ r : R, ψ (algebraMap R K r) = φ r := fun r => IsLocalization.lift_eq h2 r
  have h4 : ∀ x : K, (ψ x).fst = x := by
    have h5 : π.comp ψ = RingHom.id K := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      apply RingHom.ext
      intro r
      change π (ψ (algebraMap R K r)) = algebraMap R K r
      rw [h3]; exact RingHom.congr_fun h1 r
    exact fun x => RingHom.congr_fun h5 x
  refine ⟨fun x => (ψ x).snd, ⟨fun x y => by simp, fun x y => ?_⟩, fun i => ?_⟩
  · simp only [map_mul, TrivSqZeroExt.snd_mul, h4, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  · have h5 : ψ (var i) = φ (MvPolynomial.X i) := h3 _
    have h6 : φ (MvPolynomial.X i) = TrivSqZeroExt.inl (var i) + TrivSqZeroExt.inr (v i) := MvPolynomial.eval₂Hom_X' _ _ _
    simp only [h5, h6, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

end Existence

section Weights

variable {K ι : Type} [Field K] [Fintype ι] {x : ι → K}

theorem nodeWeight_ne_zero (hx : Function.Injective x) (i : ι) : nodeWeight x i ≠ 0 :=
  (weight_eq x i).resolve_right (not_not.mpr hx)

/-- The derivative of the interpolation formula at a node. -/
theorem sum_quotients (hx : Function.Injective x) (p : ι) {F : K[X]} (hF : Low (Fintype.card ι) F) :
    ∑ j ∈ univ.erase p, (nodeWeight x p * F.eval (x p) + nodeWeight x j * F.eval (x j)) / (x p - x j) =
      nodeWeight x p * (derivative F).eval (x p) := by
  have h0 : ∀ j ∈ univ.erase p, x p - x j ≠ 0 := fun j hj => sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hx h).symm
  have hp : ∏ j ∈ univ.erase p, (x p - x j) ≠ 0 := prod_ne_zero_iff.mpr h0
  have h1 : F = ∑ i, C (nodeWeight x i * F.eval (x i)) * Lagrange.nodal (univ.erase i) x := by
    have h2 := Lagrange.eq_interpolate (s := (univ : Finset ι)) (v := x) hx.injOn (f := F) (by
      rw [card_univ]; exact hF.degree_lt)
    rw [Lagrange.interpolate_eq_sum] at h2
    conv_lhs => rw [h2]
    apply sum_congr rfl; intro i _
    rw [div_eq_inv_mul]; rfl
  have h3 : ∀ j ∈ univ.erase p, ∏ k ∈ (univ.erase p).erase j, (x p - x k) =
      (∏ k ∈ univ.erase p, (x p - x k)) / (x p - x j) := by
    intro j hj
    rw [eq_div_iff (h0 j hj), mul_comm, mul_prod_erase (univ.erase p) (fun k => x p - x k) hj]
  have h4 : (derivative F).eval (x p) = ∑ i, nodeWeight x i * F.eval (x i) *
      (derivative (Lagrange.nodal (univ.erase i) x)).eval (x p) := by
    conv_lhs => rw [h1]
    rw [derivative_sum, eval_finsetSum]
    apply sum_congr rfl; intro i _
    rw [derivative_C_mul, eval_mul, eval_C]
  rw [h4, ← add_sum_erase _ _ (mem_univ p)]
  have h5 : (derivative (Lagrange.nodal (univ.erase p) x)).eval (x p) =
      ∑ j ∈ univ.erase p, (∏ k ∈ univ.erase p, (x p - x k)) / (x p - x j) := by
    rw [Lagrange.derivative_nodal, eval_finsetSum]
    apply sum_congr rfl; intro j hj
    rw [Lagrange.eval_nodal, h3 j hj]
  have h6 : ∀ i ∈ univ.erase p, (derivative (Lagrange.nodal (univ.erase i) x)).eval (x p) =
      (∏ k ∈ univ.erase p, (x p - x k)) / (x p - x i) := by
    intro i hi
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, mem_univ p⟩),
      Lagrange.eval_nodal, erase_right_comm, h3 i hi]
  have h7 : ∑ i ∈ univ.erase p, nodeWeight x i * F.eval (x i) * (derivative (Lagrange.nodal (univ.erase i) x)).eval (x p) =
      ∑ i ∈ univ.erase p, nodeWeight x i * F.eval (x i) * ((∏ k ∈ univ.erase p, (x p - x k)) / (x p - x i)) :=
    sum_congr rfl fun i hi => by rw [h6 i hi]
  rw [h5, h7, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro j hj
  have := h0 j hj
  rw [show nodeWeight x p = (∏ k ∈ univ.erase p, (x p - x k))⁻¹ from rfl]
  field_simp

variable [CharP K 2]

/-- The derivative of a weight, if the derivatives of the nodes are weighted values of a polynomial. -/
theorem IsDer.nodeWeight {D : K → K} (hD : IsDer D) (hx : Function.Injective x) {F : K[X]}
    (hF : Low (Fintype.card ι) F) (hv : ∀ i, D (x i) = nodeWeight x i * F.eval (x i)) (p : ι) :
    D (OddCrossing.nodeWeight x p) = OddCrossing.nodeWeight x p ^ 2 * (derivative F).eval (x p) := by
  have h0 : ∀ j ∈ univ.erase p, x p - x j ≠ 0 := fun j hj => sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hx h).symm
  have hp : ∏ j ∈ univ.erase p, (x p - x j) ≠ 0 := prod_ne_zero_iff.mpr h0
  have h1 : ∀ j, D (x p - x j) = OddCrossing.nodeWeight x p * F.eval (x p) + OddCrossing.nodeWeight x j * F.eval (x j) := by
    intro j; rw [CharTwo.sub_eq_add, hD.add, hv, hv]
  rw [OddCrossing.nodeWeight, hD.inv, hD.prod _ _ h0, sum_congr rfl fun j _ => by rw [h1 j], sum_quotients hx p hF,
    CharTwo.neg_eq]
  rw [show OddCrossing.nodeWeight x p = (∏ k ∈ univ.erase p, (x p - x k))⁻¹ from rfl]
  field_simp

/-- The square root of a quadratic relation between the arcs. Nothing is required for `L`. -/
theorem arc_root (hder : ∀ v : ι → K, ∃ D : K → K, IsDer D ∧ ∀ i, D (x i) = v i) (hx : Function.Injective x)
    (L : ι → ι → Prop) (c : ι → ι → K)
    (h : ∑ i, ∑ j, (if L i j then nodeWeight x i * nodeWeight x j * x j * c i j ^ 2 else 0) = 0) {a b : ℕ}
    (ha : 2 * a + 2 ≤ Fintype.card ι) (hb : 2 * b + 1 ≤ Fintype.card ι) :
    ∑ i, ∑ j, (if L i j then nodeWeight x i * nodeWeight x j * (x i ^ a * x j ^ b) * c i j else 0) = 0 := by
  have hlow : ∀ k < Fintype.card ι, Low (Fintype.card ι) (X ^ k : K[X]) := by
    intro k hk m hm
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have heval : ∀ (k : ℕ) i, (derivative (X ^ k : K[X])).eval (x i) = k * x i ^ (k - 1) := by
    intro k i; rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  -- the first derivation
  obtain ⟨D, hD, hv⟩ := hder fun i => nodeWeight x i * (X ^ (2 * b) : K[X]).eval (x i)
  have h1 : ∑ i, ∑ j, (if L i j then nodeWeight x i * (nodeWeight x j * x j ^ b * c i j) ^ 2 else 0) = 0 := by
    have h2 := congrArg D h
    rw [hD.zero, hD.sum] at h2
    refine Eq.trans ?_ h2
    apply sum_congr rfl; intro i _
    rw [hD.sum]
    apply sum_congr rfl; intro j _
    split_ifs
    · have h3 : ∀ i, D (nodeWeight x i) = 0 := by
        intro i
        rw [hD.nodeWeight hx (hlow _ (by omega)) hv, heval, Nat.cast_mul, Nat.cast_ofNat, h2K]; ring
      rw [mul_comm _ (c i j ^ 2), hD.sq_mul, hD.mul, hD.mul, h3, h3, hv, eval_pow, eval_X]
      ring
    · exact hD.zero.symm
  -- the second derivation
  obtain ⟨D', hD', hv'⟩ := hder fun i => nodeWeight x i * (X ^ (2 * a + 1) : K[X]).eval (x i)
  have h4 : ∑ i, ∑ j, (if L i j then nodeWeight x i * nodeWeight x j * (x i ^ a * x j ^ b) * c i j else 0) ^ 2 = 0 := by
    have h2 := congrArg D' h1
    rw [hD'.zero, hD'.sum] at h2
    refine Eq.trans ?_ h2
    apply sum_congr rfl; intro i _
    rw [hD'.sum]
    apply sum_congr rfl; intro j _
    split_ifs
    · rw [mul_comm (nodeWeight x i) (_ ^ 2), hD'.sq_mul, hD'.nodeWeight hx (hlow _ (by omega)) hv', heval, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, h2K, Nat.cast_one, Nat.add_sub_cancel]
      ring
    · rw [hD'.zero]; ring
  apply pow_eq_zero_iff (two_ne_zero) |>.mp
  rw [CharTwo.sum_sq]
  refine Eq.trans ?_ h4
  apply sum_congr rfl; intro i _
  rw [CharTwo.sum_sq]

end Weights

end OddCrossing
