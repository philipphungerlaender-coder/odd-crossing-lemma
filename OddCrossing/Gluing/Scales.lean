import OddCrossing.Gluing.Matrix
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Numbers of different sizes. Every vertex `v` gets the number `X ^ lam v * z v`, where `X` tends to zero. If every monomial
gets a suitable power of `X`, then the matrix of the local form has a limit, and the rank of the limit is a lower bound for the
rank of the local form for independent numbers. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix PowerSeries
open scoped Classical BigOperators

namespace OddCrossing

section Scales

variable {F V : Type} [Field F] [Fintype V] (lam : V → ℕ) (z : V → F) (L : V → V → Prop)

/-- The number of a vertex. -/
def scalePoint (v : V) : F⟦X⟧ := X ^ lam v * C (z v)

/-- The difference of two numbers without the power of the variable. -/
def scaleDiff (v w : V) : F⟦X⟧ := X ^ (lam v - lam w) * C (z v) - X ^ (lam w - lam v) * C (z w)

/-- The weight of a vertex without the power of the variable. -/
def scaleWeight (v : V) : F⟦X⟧ := ∏ w ∈ univ.erase v, (scaleDiff lam z v w)⁻¹

/-- The power of the variable in the weight of a vertex. -/
def scaleSum (v : V) : ℕ := ∑ w ∈ univ.erase v, min (lam v) (lam w)

variable {lam z L}

theorem scalePoint_sub (v w : V) : scalePoint lam z v - scalePoint lam z w =
    X ^ min (lam v) (lam w) * scaleDiff lam z v w := by
  rw [scalePoint, scalePoint, scaleDiff, mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 3 <;> omega

theorem constantCoeff_scaleDiff (v w : V) : constantCoeff (scaleDiff lam z v w) =
    0 ^ (lam v - lam w) * z v - 0 ^ (lam w - lam v) * z w := by
  simp only [scaleDiff, map_sub, map_mul, map_pow, constantCoeff_X, constantCoeff_C]

theorem constantCoeff_scaleWeight (v : V) : constantCoeff (scaleWeight lam z v) =
    ∏ w ∈ univ.erase v, (0 ^ (lam v - lam w) * z v - 0 ^ (lam w - lam v) * z w)⁻¹ := by
  rw [scaleWeight, map_prod]
  exact prod_congr rfl fun w _ => by rw [constantCoeff_inv, constantCoeff_scaleDiff]

variable (lam z L) in
/-- An entry of the matrix of the local form, multiplied by a power of the variable. -/
def scaleEntry (c α β : ℕ) : F⟦X⟧ := ∑ v, ∑ w, if v ≠ w ∧ L v w then
  X ^ (c + α * lam v + β * lam w + min (lam v) (lam w) - (scaleSum lam v + scaleSum lam w)) *
    (scaleWeight lam z v * scaleWeight lam z w * scaleDiff lam z v w * (C (z v) ^ α * C (z w) ^ β)) else 0

theorem constantCoeff_scaleEntry (c α β : ℕ) : constantCoeff (scaleEntry lam z L c α β) =
    ∑ v, ∑ w, if v ≠ w ∧ L v w then
      0 ^ (c + α * lam v + β * lam w + min (lam v) (lam w) - (scaleSum lam v + scaleSum lam w)) *
        (constantCoeff (scaleWeight lam z v) * constantCoeff (scaleWeight lam z w) *
          (0 ^ (lam v - lam w) * z v - 0 ^ (lam w - lam v) * z w) * (z v ^ α * z w ^ β)) else 0 := by
  rw [scaleEntry, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · simp only [map_mul, map_pow, constantCoeff_X, constantCoeff_C, constantCoeff_scaleDiff]
  · exact map_zero _

section Large

variable {K : Type} [Field K] [Algebra F⟦X⟧ K] [IsFractionRing F⟦X⟧ K]

theorem algebraMap_inv {φ : F⟦X⟧} (h : constantCoeff φ ≠ 0) : algebraMap F⟦X⟧ K φ⁻¹ = (algebraMap F⟦X⟧ K φ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.mul_inv_cancel φ h, map_one]

theorem algebraMap_X_ne : algebraMap F⟦X⟧ K X ≠ 0 := by
  intro h; exact PowerSeries.X_ne_zero (IsFractionRing.injective F⟦X⟧ K (h.trans (map_zero _).symm))

theorem nodeWeight_scale (hz : ∀ v w, v ≠ w → constantCoeff (scaleDiff lam z v w) ≠ 0) (v : V) :
    nodeWeight (fun v => algebraMap F⟦X⟧ K (scalePoint lam z v)) v =
      (algebraMap F⟦X⟧ K X ^ scaleSum lam v)⁻¹ * algebraMap F⟦X⟧ K (scaleWeight lam z v) := by
  rw [nodeWeight, scaleSum, ← prod_pow_eq_pow_sum, scaleWeight, map_prod, ← prod_inv_distrib, ← prod_inv_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun w hw => ?_
  rw [algebraMap_inv (hz v w (ne_of_mem_erase hw).symm), ← map_sub, scalePoint_sub, map_mul, map_pow, mul_inv]

theorem algebraMap_scaleEntry (hz : ∀ v w, v ≠ w → constantCoeff (scaleDiff lam z v w) ≠ 0) {c α β : ℕ}
    (h : ∀ v w, v ≠ w → scaleSum lam v + scaleSum lam w ≤ c + α * lam v + β * lam w + min (lam v) (lam w)) :
    algebraMap F⟦X⟧ K (scaleEntry lam z L c α β) = algebraMap F⟦X⟧ K X ^ c * ∑ v, ∑ w, if v ≠ w ∧ L v w then
      nodeWeight (fun v => algebraMap F⟦X⟧ K (scalePoint lam z v)) v *
        nodeWeight (fun v => algebraMap F⟦X⟧ K (scalePoint lam z v)) w *
        (algebraMap F⟦X⟧ K (scalePoint lam z v) - algebraMap F⟦X⟧ K (scalePoint lam z w)) *
        (algebraMap F⟦X⟧ K (scalePoint lam z v) ^ α * algebraMap F⟦X⟧ K (scalePoint lam z w) ^ β) else 0 := by
  have hX : algebraMap F⟦X⟧ K X ≠ 0 := algebraMap_X_ne
  rw [scaleEntry, map_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with h1
  · rw [nodeWeight_scale hz, nodeWeight_scale hz, ← map_sub, scalePoint_sub, map_mul, map_pow, pow_sub₀ _ hX (h v w h1.1)]
    simp only [scalePoint, map_mul, map_pow, mul_pow, pow_add, mul_inv, ← pow_mul]
    rw [mul_comm α, mul_comm β]
    ring
  · rw [map_zero, mul_zero]

end Large

/-- **The limit for numbers of different sizes.** The sum of the dimension of the radical and the rank of the limit is at most the
number of the monomials. -/
theorem finrank_radical_scales [Algebra (ZMod 2) F] {I : Type} [Fintype I] {a b : ℕ} (d₁ : I → Fin a) (d₂ : I → Fin b)
    (sh : I → ℕ) (hz : ∀ v w, v ≠ w → constantCoeff (scaleDiff lam z v w) ≠ 0)
    (h : ∀ s t v w, v ≠ w → scaleSum lam v + scaleSum lam w ≤
      sh s + sh t + ((d₁ t : ℕ) + d₂ s) * lam v + ((d₂ t : ℕ) + d₁ s) * lam w + min (lam v) (lam w)) :
    finrank (RatFun V) (radical (var : V → RatFun V) L a b) +
      (Matrix.of fun s t => constantCoeff (scaleEntry lam z L (sh s + sh t) ((d₁ t : ℕ) + d₂ s) ((d₂ t : ℕ) + d₁ s))).rank ≤
        a * b := by
  let K := FractionRing F⟦X⟧
  let ψ := algebraMap F⟦X⟧ K
  let _ : Algebra (ZMod 2) K := (ψ.comp (C.comp (algebraMap (ZMod 2) F))).toAlgebra
  let ζ : V → K := fun v => ψ (scalePoint lam z v)
  have hinj : Function.Injective ζ := by
    intro v w hvw
    by_contra hne
    have h1 : scalePoint lam z v - scalePoint lam z w = 0 := sub_eq_zero.mpr (IsFractionRing.injective F⟦X⟧ K hvw)
    rw [scalePoint_sub] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    exact hz v w hne (by rw [h2, map_zero])
  let M : Matrix I I F⟦X⟧ := fun s t => scaleEntry lam z L (sh s + sh t) ((d₁ t : ℕ) + d₂ s) ((d₂ t : ℕ) + d₁ s)
  have h1 := finrank_radical_var_le (L := L) (m := a) (n := b) (x := ζ) hinj
  have h2 := finrank_radical_add_rank (L := L) (m := a) (n := b) ζ
  have h3 : (M.map constantCoeff).rank ≤ (M.map ψ).rank := rank_map_le (F := K) (constantCoeff (R := F)) M
  let emb : I → Fin a × Fin b := fun s => (d₁ s, d₂ s)
  let D : Matrix I I K := diagonal fun s => ψ X ^ sh s
  have h4 : M.map ψ = D * (wMatrix (nodeWeight ζ) ζ L a b).submatrix emb emb * D := by
    ext s t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.submatrix_apply]
    refine (algebraMap_scaleEntry (K := K) hz (h s t)).trans ?_
    rw [pow_add]
    have h5 : ∀ A : K, ψ X ^ sh s * ψ X ^ sh t * A = ψ X ^ sh s * A * ψ X ^ sh t := fun A => by ring
    refine (h5 _).trans ?_
    congr 2
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    split_ifs
    · simp only [emb, pow_add, ζ]; ring
    · rfl
  have h5 : (M.map ψ).rank ≤ (wMatrix (nodeWeight ζ) ζ L a b).rank := by
    rw [h4]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _))
  have h6 : (Matrix.of fun s t => constantCoeff (scaleEntry lam z L (sh s + sh t) ((d₁ t : ℕ) + d₂ s) ((d₂ t : ℕ) + d₁ s))) =
      M.map constantCoeff := rfl
  rw [h6]
  omega

end Scales

end OddCrossing
