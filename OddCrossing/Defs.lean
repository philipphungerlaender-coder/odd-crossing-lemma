import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import OAI.Combinatorics.CompleteCrossing.Drawing

/-! Definitions: the independent odd crossing number and the local form at a vertex. -/

open OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

noncomputable section

/-! ### The independent odd crossing number -/

section Drawings

variable {V E : Type} {G : Graph V E}

/-- The number of common points of the interiors of two edges in a drawing. In an admissible drawing the two edges
cross in each of these points. -/
def crossings (D : AdmissibleDrawing G) (e f : E) : ℕ :=
  (edgeInterior D.toContinuousDrawing e ∩ edgeInterior D.toContinuousDrawing f).ncard

/-- The edges `e` and `f` have no common endpoint. -/
def Independent (G : Graph V E) (e f : E) : Prop :=
  G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧ G.dst e ≠ G.dst f

/-- The unordered pairs of edges that have no common endpoint and cross an odd number of times. There is no condition
on the crossings of edges with a common endpoint. -/
def oddPairs (D : AdmissibleDrawing G) : Set (Sym2 E) :=
  {P | ∃ e f, P = s(e, f) ∧ Independent G e f ∧ Odd (crossings D e f)}

/-- The number of these pairs. -/
def independentOddCount (D : AdmissibleDrawing G) : ℕ := (oddPairs D).ncard

/-- The independent odd crossing number of a graph. -/
def independentOddCrossingNumber (G : Graph V E) : ℕ := sInf (Set.range (independentOddCount (G := G)))

/-- The number of edges at a vertex. -/
def degree (G : Graph V E) (v : V) : ℕ := {e | G.src e = v ∨ G.dst e = v}.ncard

end Drawings

/-! ### The local form at a vertex -/

section Local

/-- The field of rational functions in the variables `X i`, `i ∈ ι`, over the field with two elements. -/
abbrev RatFun (ι : Type) : Type := FractionRing (MvPolynomial ι (ZMod 2))

/-- The variable `X i` as an element of this field. -/
def var {ι : Type} (i : ι) : RatFun ι := algebraMap (MvPolynomial ι (ZMod 2)) (RatFun ι) (MvPolynomial.X i)

/-- Exactly one of `L i j` and `L j i` holds for all `i ≠ j`. -/
def IsTournament {ι : Type} (L : ι → ι → Prop) : Prop := ∀ i j, i ≠ j → (L i j ↔ ¬L j i)

variable {ι K : Type} [Fintype ι] [Field K]

/-- The value at `(x, y)` of the polynomial with the coefficients `P a b`. Its degree is less than `m` in the first
variable and less than `n` in the second variable. -/
def value {m n : ℕ} (P : Fin m → Fin n → K) (x y : K) : K := ∑ a, ∑ b, P a b * x ^ (a : ℕ) * y ^ (b : ℕ)

/-- The weights `1 / ∏ (x i - x j)`, where `j` runs through all indices different from `i`. -/
def nodeWeight (x : ι → K) (i : ι) : K := (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

/-- The local form of a tournament `L`. -/
def localForm (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P Q : Fin m → Fin n → K) : K :=
  ∑ i, ∑ j, if i ≠ j ∧ L i j then
    nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * value Q (x j) (x i) else 0

theorem value_add {m n : ℕ} (P P' : Fin m → Fin n → K) (x y : K) :
    value (P + P') x y = value P x y + value P' x y := by
  simp only [value, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem value_smul {m n : ℕ} (c : K) (P : Fin m → Fin n → K) (x y : K) : value (c • P) x y = c * value P x y := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The polynomials that are orthogonal to all polynomials with the same bounds for the degrees. The dimension of this
space is the defect of the tournament. -/
def radical (x : ι → K) (L : ι → ι → Prop) (m n : ℕ) : Submodule K (Fin m → Fin n → K) where
  carrier := {P | ∀ Q : Fin m → Fin n → K, localForm x L P Q = 0}
  zero_mem' Q := by simp [localForm, value]
  add_mem' {P P'} h h' Q := by
    have e : localForm x L (P + P') Q = localForm x L P Q + localForm x L P' Q := by
      simp only [localForm, value_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e, h Q, h' Q, add_zero]
  smul_mem' c P h Q := by
    have e : localForm x L (c • P) Q = c * localForm x L P Q := by
      simp only [localForm, value_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e, h Q, mul_zero]

/-- For every tournament with `d` vertices the local form on the polynomials of degree at most `α` in the first and at
most `β` in the second variable is not degenerate. It is used for `α + β = d - 3`. Conjecture D of Schulze says that
this is true for all `α` and `β`. -/
def Detector (d α β : ℕ) : Prop :=
  ∀ L : Fin d → Fin d → Prop, IsTournament L → ∀ P : Fin (α + 1) → Fin (β + 1) → RatFun (Fin d),
    (∀ Q : Fin (α + 1) → Fin (β + 1) → RatFun (Fin d), localForm var L P Q = 0) → P = 0

end Local

end

end OddCrossing
