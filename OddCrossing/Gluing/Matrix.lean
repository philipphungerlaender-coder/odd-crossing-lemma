import OddCrossing.Transfer.BaseChange
import OddCrossing.Form.Derivation
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-! The matrix of the local form. The rank of a matrix does not increase if the variables get special values. So the radical of the local
form for independent variables is at most as large as the radical for any other different numbers. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix
open scoped Classical BigOperators

namespace OddCrossing

section Rank

/-- A matrix of rank `r` over a field has an `r × r` submatrix with determinant different from zero. -/
theorem exists_minor {K m n : Type} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Fin A.rank → n, LinearIndependent K fun a => A.col (g a) := by
    have h1 := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
    rw [← A.rank_eq_finrank_span_cols] at h1
    obtain ⟨f, hf, -, hi⟩ := h1
    choose g hg using hf
    exact ⟨g, by simpa only [hg] using hi⟩
  let B : Matrix m (Fin A.rank) K := A.submatrix id g
  have hB : B.rank = A.rank := by
    rw [B.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hg).trans (Fintype.card_fin _)
  obtain ⟨f, hf⟩ : ∃ f : Fin A.rank → m, LinearIndependent K fun a => B.row (f a) := by
    have h1 := Submodule.exists_fun_fin_finrank_span_eq K (Set.range B.row)
    rw [← B.rank_eq_finrank_span_row, hB] at h1
    obtain ⟨f, hf, -, hi⟩ := h1
    choose g hg using hf
    exact ⟨g, by simpa only [hg] using hi⟩
  refine ⟨f, g, ?_⟩
  have h1 : IsUnit (A.submatrix f g) := Matrix.linearIndependent_rows_iff_isUnit.mp hf
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).ne_zero

/-- The rank does not increase if the variables get special values, compared with any values without algebraic relations. -/
theorem rank_map_le_injective {R K F m n : Type} [CommRing R] [Field K] [Field F] [Fintype m] [Fintype n] (φ : R →+* K)
    {g : R →+* F} (hg : Function.Injective g) (M : Matrix m n R) : (M.map φ).rank ≤ (M.map g).rank := by
  obtain ⟨f, f', h⟩ := exists_minor (M.map φ)
  have h1 : ((M.submatrix f f').map φ).det ≠ 0 := h
  have h2 : (M.submatrix f f').det ≠ 0 := by
    intro h0
    apply h1
    change (φ.mapMatrix (M.submatrix f f')).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have h3 : (((M.map g).submatrix f f').det) ≠ 0 := by
    change (g.mapMatrix (M.submatrix f f')).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h0 => h2 (hg (h0.trans (map_zero _).symm))
  have h4 : ((M.map g).submatrix f f').rank = (M.map φ).rank := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h3)), Fintype.card_fin]
  rw [← h4]
  exact Matrix.rank_submatrix_le _ _ _

/-- The rank does not increase if the variables get special values, compared with the rational functions. -/
theorem rank_map_le {R K F m n : Type} [CommRing R] [IsDomain R] [Field K] [Field F] [Algebra R F] [IsFractionRing R F]
    [Fintype m] [Fintype n] (φ : R →+* K) (M : Matrix m n R) : (M.map φ).rank ≤ (M.map (algebraMap R F)).rank :=
  rank_map_le_injective φ (IsFractionRing.injective R F) M

variable {K : Type} [Field K]

theorem rank_smul_ne {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {δ : K} (hδ : δ ≠ 0) (A : Matrix ι' κ' K) :
    (δ • A).rank = A.rank := by
  rw [Matrix.rank, Matrix.rank]
  have h : (δ • A).mulVecLin = δ • A.mulVecLin := by
    ext v; simp
  rw [h, LinearMap.range_smul _ _ hδ]

theorem rank_add_ker {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card b := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  exact h

end Rank

section Form

variable {R S K ι : Type} [CommRing R] [CommRing S] [Field K] [Fintype ι] {L : ι → ι → Prop} {m n : ℕ}

/-- The matrix of the local form, with any weights. -/
def wMatrix (w y : ι → R) (L : ι → ι → Prop) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) R := fun s t =>
  ∑ i, ∑ j, if i ≠ j ∧ L i j then
    w i * w j * (y i - y j) * (y i ^ (t.1 : ℕ) * y j ^ (t.2 : ℕ)) * (y j ^ (s.1 : ℕ) * y i ^ (s.2 : ℕ)) else 0

theorem wMatrix_map (φ : R →+* S) (w y : ι → R) :
    (wMatrix w y L m n).map φ = wMatrix (fun i => φ (w i)) (fun i => φ (y i)) L m n := by
  ext s t
  simp only [wMatrix, Matrix.map_apply, map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [map_mul, map_sub, map_pow]
  · exact map_zero φ

theorem wMatrix_smul (δ : R) (w y : ι → R) : wMatrix (fun i => δ * w i) y L m n = δ ^ 2 • wMatrix w y L m n := by
  ext s t
  simp only [wMatrix, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem localForm_eq_matrix (x : ι → K) (P Q : Fin m → Fin n → K) : localForm x L P Q =
    ∑ s : Fin m × Fin n, Q s.1 s.2 * (wMatrix (nodeWeight x) x L m n *ᵥ fun t => P t.1 t.2) s := by
  have h : ∀ (f : ι → ι → (Fin m × Fin n) → K) (g : Fin m × Fin n → K),
      ∑ t, (∑ i, ∑ j, f i j t) * g t = ∑ i, ∑ j, ∑ t, f i j t * g t := by
    intro f g
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [localForm_expand, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
  refine Eq.trans ?_ (h _ _).symm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Fintype.sum_prod_type]
    simp only [value, mul_sum, sum_mul]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    ring
  · simp

theorem finrank_radical_add_rank (x : ι → K) :
    finrank K (radical x L m n) + (wMatrix (nodeWeight x) x L m n).rank = m * n := by
  set M := wMatrix (nodeWeight x) x L m n with hM
  let e : (Fin m × Fin n → K) ≃ₗ[K] (Fin m → Fin n → K) := LinearEquiv.curry K K (Fin m) (Fin n)
  have h1 : radical x L m n = (LinearMap.ker M.mulVecLin).map e.toLinearMap := by
    ext P
    constructor
    · intro hP
      refine ⟨fun t => P t.1 t.2, ?_, rfl⟩
      change M *ᵥ (fun t => P t.1 t.2) = 0
      funext s
      have h2 := hP fun a b => if (a, b) = s then 1 else 0
      rw [localForm_eq_matrix, sum_eq_single s] at h2
      · simpa using h2
      · intro t _ ht; rw [ite_eq_right (by simpa using ht), zero_mul]
      · intro h; exact absurd (mem_univ s) h
    · rintro ⟨f, hf, rfl⟩ Q
      rw [localForm_eq_matrix]
      have h2 : M *ᵥ (fun t => e.toLinearMap f t.1 t.2) = 0 := hf
      rw [h2]
      simp
  have h2 := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  rw [h1, LinearEquiv.finrank_map_eq, Matrix.rank]
  omega

/-- The radical has at most the dimension of the space. -/
theorem finrank_radical_le_mul {K ι : Type} [Field K] [Fintype ι] (x : ι → K) (L : ι → ι → Prop) (m n : ℕ) :
    finrank K (radical x L m n) ≤ m * n := by
  have := finrank_radical_add_rank (L := L) (m := m) (n := n) x
  omega

/-- The products of the differences, as polynomials. -/
def diffProd (ι : Type) [Fintype ι] (k : ι) : MvPolynomial ι (ZMod 2) :=
  ∏ j ∈ univ.erase k, (MvPolynomial.X k - MvPolynomial.X j)

/-- The matrix of the local form without denominators. -/
def polyMatrix (L : ι → ι → Prop) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) (MvPolynomial ι (ZMod 2)) :=
  wMatrix (fun i => ∏ k ∈ univ.erase i, diffProd ι k) MvPolynomial.X L m n

theorem rank_polyMatrix (ψ : MvPolynomial ι (ZMod 2) →+* K) {y : ι → K} (hψ : ∀ i, ψ (MvPolynomial.X i) = y i)
    (hy : Function.Injective y) : ((polyMatrix L m n).map ψ).rank = (wMatrix (nodeWeight y) y L m n).rank := by
  have h1 : ∀ k, ψ (diffProd ι k) = (nodeWeight y k)⁻¹ := by
    intro k
    rw [diffProd, map_prod, nodeWeight, inv_inv]
    exact prod_congr rfl fun j _ => by rw [map_sub, hψ, hψ]
  have h2 : ∀ k, ψ (diffProd ι k) ≠ 0 := fun k => by rw [h1]; exact inv_ne_zero (nodeWeight_ne_zero hy k)
  have h3 : ∀ i, ψ (∏ k ∈ univ.erase i, diffProd ι k) = (∏ k, ψ (diffProd ι k)) * nodeWeight y i := by
    intro i
    rw [map_prod, ← mul_prod_erase univ (fun k => ψ (diffProd ι k)) (mem_univ i), h1 i]
    field_simp [nodeWeight_ne_zero hy i]
  rw [polyMatrix, wMatrix_map, funext h3, funext hψ, wMatrix_smul]
  exact rank_smul_ne (pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ => h2 k)) _

/-- **The radical for independent variables is at most as large as the radical for any different numbers.** -/
theorem finrank_radical_var_le [Algebra (ZMod 2) K] {x : ι → K} (hx : Function.Injective x) :
    finrank (RatFun ι) (radical (var : ι → RatFun ι) L m n) ≤ finrank K (radical x L m n) := by
  have h1 := finrank_radical_add_rank (L := L) (m := m) (n := n) x
  have h2 := finrank_radical_add_rank (L := L) (m := m) (n := n) (var : ι → RatFun ι)
  have h3 := rank_map_le (F := RatFun ι) (MvPolynomial.aeval (R := ZMod 2) x).toRingHom (polyMatrix L m n)
  rw [rank_polyMatrix (L := L) (y := x) _ (fun i => MvPolynomial.aeval_X x i) hx,
    rank_polyMatrix (L := L) (y := (var : ι → RatFun ι)) _ (fun i => rfl) var_injective] at h3
  omega

/-- Numbers without algebraic relations are as good as independent variables. -/
theorem finrank_radical_generic {K : Type} [Field K] {g : MvPolynomial ι (ZMod 2) →+* K} (hg : Function.Injective g) {x : ι → K}
    (hx : ∀ u, g (MvPolynomial.X u) = x u) :
    finrank K (radical x L m n) ≤ finrank (RatFun ι) (radical (var : ι → RatFun ι) L m n) := by
  have hx1 : Function.Injective x := fun u w h => by
    rw [← hx, ← hx] at h
    exact MvPolynomial.X_injective (hg h)
  have h3 := rank_map_le_injective (algebraMap (MvPolynomial ι (ZMod 2)) (RatFun ι)) hg (polyMatrix L m n)
  rw [rank_polyMatrix (L := L) (m := m) (n := n) g hx hx1,
    rank_polyMatrix (L := L) (m := m) (n := n) (y := (var : ι → RatFun ι)) _ (fun i => rfl) var_injective] at h3
  have h6 := finrank_radical_add_rank (L := L) (m := m) (n := n) x
  have h7 := finrank_radical_add_rank (L := L) (m := m) (n := n) (var : ι → RatFun ι)
  omega

end Form

/-- Names of the vertices do not matter. -/
theorem finrank_radical_equiv {V W : Type} [Fintype V] [Fintype W] (e : W ≃ V) (L : V → V → Prop) (m n : ℕ) :
    finrank (RatFun V) (radical (var : V → RatFun V) L m n) ≤
      finrank (RatFun W) (radical (var : W → RatFun W) (fun a b => L (e a) (e b)) m n) := by
  rw [← radical_reindex e (var : V → RatFun V) L m n]
  exact finrank_radical_var e e.injective _ m n

theorem IsTournament.comap {V W : Type} {L : V → V → Prop} (hL : IsTournament L) {f : W → V} (hf : Function.Injective f) :
    IsTournament fun a b => L (f a) (f b) := fun _ _ h => hL _ _ (hf.ne h)

section Weights

open Polynomial

variable {K ι : Type} [Field K] [Fintype ι] {x : ι → K}

theorem sum_nodeWeight_pow (hx : Function.Injective x) {e : ℕ} (he : e + 2 ≤ Fintype.card ι) :
    ∑ i, nodeWeight x i * x i ^ e = 0 := by
  have h1 := sum_weight hx (P := (X ^ e : K[X])) (fun m hm => by rw [coeff_X_pow, ite_eq_right (by omega)])
  simp only [eval_pow, eval_X] at h1
  rw [coeff_X_pow, ite_eq_right (by omega)] at h1
  exact h1

end Weights

end OddCrossing
