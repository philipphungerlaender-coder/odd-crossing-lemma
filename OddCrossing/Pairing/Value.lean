import OddCrossing.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Perm

/-! The value of a pair of sets of vertices: the number of the bijections with all arcs in the same direction, modulo two. The two
theorems about the parity are statements about these values. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace OddCrossing

section Defs

variable {V : Type}

/-- The number of the bijections from `X` to `Y` such that all arcs go from `X` to `Y`. -/
noncomputable def matchingCount (L : V → V → Prop) (X Y : Finset V) : ℕ :=
  Fintype.card {φ : {v // v ∈ X} ≃ {v // v ∈ Y} // ∀ x, L x.val (φ x).val}

/-- The number of the bijections with all arcs from `X` to `Y` or all arcs from `Y` to `X`, modulo two. -/
noncomputable def pairValue (L : V → V → Prop) (X Y : Finset V) : ZMod 2 := matchingCount L X Y + matchingCount L Y X

theorem pairValue_comm (L : V → V → Prop) (X Y : Finset V) : pairValue L X Y = pairValue L Y X := add_comm _ _

/-- Four disjoint classes with `s` elements. -/
def FourClasses (s : ℕ) (X₀ X₁ X₂ X₃ : Finset V) : Prop :=
  #X₀ = s ∧ #X₁ = s ∧ #X₂ = s ∧ #X₃ = s ∧ Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₀ X₃ ∧ Disjoint X₁ X₂ ∧ Disjoint X₁ X₃ ∧
    Disjoint X₂ X₃

/-- The value of the rule Q for four classes and two more vertices. -/
noncomputable def ruleQ (L : V → V → Prop) (X₀ X₁ X₂ X₃ : Finset V) (k₁ k₂ : V) : ZMod 2 :=
  pairValue L (insert k₁ X₀) (insert k₂ X₁) * pairValue L (insert k₁ X₂) (insert k₂ X₃) * pairValue L X₀ X₃ * pairValue L X₂ X₁ +
    pairValue L (insert k₁ X₀) (insert k₂ X₃) * pairValue L (insert k₁ X₂) (insert k₂ X₁) * pairValue L X₀ X₁ * pairValue L X₂ X₃

end Defs

end OddCrossing
