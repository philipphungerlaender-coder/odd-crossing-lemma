import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Path

/-!
# A crossing lemma for the independent odd crossing number: definitions and statements

The definitions of graphs, drawings in the plane and the crossing number are the ones of OpenAI's proof for complete graphs
(`lean/OAI/Combinatorics/CompleteCrossing/Drawing.lean` in github.com/openai/math, commit 0364b3e, Apache License 2.0).
Everything in the namespace `OddCrossing` is new.
-/

namespace OAI

noncomputable section
open Set
open scoped BigOperators Classical

namespace Paper170

abbrev Plane := ℝ × ℝ

/-- One chosen orientation of each edge of a finite simple graph. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e
  simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f)) → e = f

variable {V E : Type} (G : Graph V E)

/-- Actual injective continuous edge arcs, with unrestricted routing. -/
structure ContinuousDrawing where
  vertex : V → Plane
  vertex_injective : Function.Injective vertex
  edge : ∀ e : E, Path (vertex (G.src e)) (vertex (G.dst e))
  edge_injective : ∀ e, Function.Injective (edge e)
  interior_avoids_vertices : ∀ e t, t ∈ Ioo (0 : unitInterval) 1 →
    ∀ v, edge e t ≠ vertex v

variable {G}

def edgeInterior (D : ContinuousDrawing G) (e : E) : Set Plane :=
  D.edge e '' Ioo (0 : unitInterval) 1

/-- A proper double crossing is locally homeomorphic to two coordinate axes. -/
structure ProperCrossing (A B : Set Plane) (x : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    x ∈ chart.source ∧ chart x = (0, 0) ∧
    chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
    chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}

/-- Spatial intersection points. Different meetings of the same pair remain distinct. -/
def crossingPoints (D : ContinuousDrawing G) : Set Plane :=
  {x | ∃ e f : E, e ≠ f ∧ x ∈ edgeInterior D e ∧ x ∈ edgeInterior D f}

structure AdmissibleDrawing (G : Graph V E) extends ContinuousDrawing G where
  crossings_finite : (crossingPoints toContinuousDrawing).Finite
  crossings_proper : ∀ e f, e ≠ f → ∀ x,
    x ∈ edgeInterior toContinuousDrawing e → x ∈ edgeInterior toContinuousDrawing f →
      ProperCrossing (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f) x
  no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
      edgeInterior toContinuousDrawing g = ∅

def crossingCount (D : AdmissibleDrawing G) : ℕ := D.crossings_finite.toFinset.card

/-- The minimum spatial crossing count over admissible drawings. -/
def ordinaryCrossingNumber (G : Graph V E) : ℕ := sInf (range (@crossingCount V E G))

end Paper170

end

end OAI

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

end Local

/-! ### Statements -/

/-- The independent odd crossing number is at most the crossing number. So all lower bounds below also hold for the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  sorry

/-- **The crossing lemma with the constant `8 / 135`, for all graphs.** With `c = e / n` the last factor is `1 - 3 / (2 * c - 15)`. -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (h : 9 * n ≤ e) :
    8 / 135 * (e ^ 3 / n ^ 2) * (1 - 3 * n / (2 * e - 15 * n)) ≤ independentOddCrossingNumber G := by
  sorry

/-- Every constant below `8 / 135` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 8 / 135) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The crossing lemma for bipartite graphs.** The classes have `m₁` and `m₂` vertices. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) (h : 15 * m₁ ≤ e) :
    4 / 135 * (e ^ 3 / (m₁ * m₂)) * (1 - 3 * m₂ / e) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The local form for the smaller degree three.** For every tournament with `B + 5` vertices the form on the polynomials of
degree less than `4` in the first and less than `B` in the second variable is nonsingular. -/
theorem localForm_nonsingular {ι : Type} [Fintype ι] (B : ℕ) (hι : Fintype.card ι = B + 5) (L : ι → ι → Prop)
    (hL : IsTournament L) (P : Fin 4 → Fin B → RatFun ι) (hP : ∀ Q : Fin 4 → Fin B → RatFun ι, localForm var L P Q = 0) :
    P = 0 := by
  sorry

/-- **Graphs with a lower bound for the degrees.** Let all degrees be at least `t` times the average degree `2 * e / n`. Then every
constant below `t / 16` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. There is no condition on the largest
degree. -/
theorem crossing_lemma_min_degree {t k : ℝ} (hk : k < t / 16) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → (∀ v, t * (2 * e / n) ≤ degree G v) → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Bipartite graphs with a lower bound for the degrees in the first class.** Let all degrees in the first class be at least `t`
times their average `e / m₁`. Then every constant below `t / 32` is possible for all graphs with `e ≥ C * m₁` and `e ≥ C * m₂`.
There is no condition on the degrees in the second class. -/
theorem crossing_lemma_min_degree_bipartite {t k : ℝ} (hk : k < t / 32) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m₁ m₂ e : ℝ),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B → e = Fintype.card E →
        C * m₁ ≤ e → C * m₂ ≤ e → (∀ a, t * (e / m₁) ≤ degree G (Sum.inl a)) →
          k * (e ^ 3 / (m₁ * m₂)) ≤ independentOddCrossingNumber G := by
  sorry

/-- It is enough that the vertices with a degree of at least `t` times the average degree have at least the fraction `m` of all
endpoints of edges. -/
theorem crossing_lemma_large_fraction {t m k : ℝ} (ht : 0 < t) (hm : 0 < m) (hk : k < t * m ^ 2 / 16) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → m * (2 * e) ≤ ∑ v with t * (2 * e / n) ≤ degree G v, (degree G v : ℝ) →
        k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- An explicit bound in terms of the smallest degree `δ` and the largest degree `Δ`. -/
theorem min_degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {δ Δ : ℕ} (h1 : ∀ v, δ ≤ degree G v)
    (h2 : ∀ v, degree G v ≤ Δ) :
    (δ : ℝ) * Fintype.card E ^ 2 / (32 * Fintype.card V) - 9 / 16 * (Δ * Fintype.card E) ≤ independentOddCrossingNumber G := by
  sorry

/-- The same for bipartite graphs. All degrees in the first class are between `δ` and `Δ`. -/
theorem min_degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {δ Δ : ℕ} (h1 : ∀ a, δ ≤ degree G (Sum.inl a))
    (h2 : ∀ a, degree G (Sum.inl a) ≤ Δ) :
    ((δ : ℝ) - 4) * Fintype.card E ^ 2 / (32 * Fintype.card B) - ((Δ : ℝ) - 1) * Fintype.card E / 2 ≤
      independentOddCrossingNumber G := by
  sorry

/-- **Regular graphs**, with the constant `1 / 16`. With `c = e / n` the last factor is `1 - 18 / c`. -/
theorem regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    e ^ 3 / (16 * n ^ 2) * (1 - 18 * n / e) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Regular bipartite graphs**, with the constant `1 / 8`. With `c = e / n` the last factor is `1 - 10 / c`. -/
theorem regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    e ^ 3 / (8 * n ^ 2) * (1 - 10 * n / e) ≤ independentOddCrossingNumber G := by
  sorry

end

end OddCrossing
