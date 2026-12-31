import OAI.Combinatorics.CompleteCrossing.CirclePlacement
import OddCrossing.Drawing.Parity
import OddCrossing.Transfer.Matrix
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The transfer theorem for drawings of bipartite graphs. -/

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Count

variable {V E : Type} [Fintype E] {G : Graph V E}

omit [Fintype E] in
theorem crossings_comm (D : AdmissibleDrawing G) (e f : E) : crossings D e f = crossings D f e := by
  unfold crossings; rw [Set.inter_comm]

omit [Fintype E] in
theorem Independent.symm {e f : E} (h : Independent G e f) : Independent G f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Every unordered pair gives two ordered pairs. -/
theorem two_mul_independentOddCount (D : AdmissibleDrawing G) :
    Nat.card {ef : E × E // Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} = 2 * independentOddCount D := by
  let H : SimpleGraph E :=
    { Adj := fun e f => Independent G e f ∧ Odd (crossings D e f)
      symm := ⟨fun e f h => ⟨h.1.symm, by rw [crossings_comm]; exact h.2⟩⟩
      loopless := ⟨fun e h => h.1.1 rfl⟩ }
  have h1 : H.edgeSet = oddPairs D := by
    ext P
    induction P using Sym2.ind with
    | _ e f =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro h; exact ⟨e, f, rfl, h.1, h.2⟩
      · rintro ⟨e', f', h, h1, h2⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1.symm, by rw [crossings_comm]; exact h2⟩
  have h2 := H.dart_card_eq_twice_card_edges
  have h3 : #H.edgeFinset = independentOddCount D := by
    unfold independentOddCount
    rw [← h1, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← h3, ← h2, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ef => ⟨ef.val, ef.property⟩
      invFun := fun d => ⟨d.toProd, d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The independent odd crossing number is attained. -/
theorem exists_independentOddCount [Fintype V] (G : Graph V E) :
    ∃ D : AdmissibleDrawing G, independentOddCount D = independentOddCrossingNumber G := by
  obtain ⟨D₀⟩ := admissible_drawing_exists G
  exact Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr ⟨D₀⟩)

theorem independentOddCount_le (D : AdmissibleDrawing G) : independentOddCount D ≤ crossingCount D := by
  have h1 := two_mul_independentOddCount D
  have h2 := sum_pairCrossings_card D
  have h3 : Nat.card {ef : E × E // Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} ≤
      ∑ e, ∑ f, (pairCrossings D e f).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← Fintype.sum_prod_type']
    apply sum_le_sum; rintro ⟨e, f⟩ _
    split_ifs with h
    · obtain ⟨h4, h5⟩ := h
      have h6 : (pairCrossings D e f).card = crossings D e f := by
        unfold crossings
        rw [← Set.ncard_coe_finset]
        congr 1; ext x
        have hef : e ≠ f := by rintro rfl; exact h4.1 rfl
        simp only [pairCrossings, coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨e, f, hef, h.1, h.2⟩, hef, h.1, h.2⟩⟩
      rw [h6]; exact h5.pos
    · exact Nat.zero_le _
  omega

end Count

section Classes

variable {V E A B E' : Type} {G : Graph V E}

/-- The edges `η e` have the endpoints `α (a e)` and `β (b e)`. -/
def Ends (G : Graph V E) (α : A → V) (β : B → V) (η : E' → E) (a : E' → A) (b : E' → B) : Prop :=
  ∀ e, (G.src (η e) = α (a e) ∧ G.dst (η e) = β (b e)) ∨ (G.src (η e) = β (b e) ∧ G.dst (η e) = α (a e))

theorem Ends.sum {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (φ : V → ZMod 2) (e : E') : φ (G.src (η e)) + φ (G.dst (η e)) = φ (α (a e)) + φ (β (b e)) := by
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact add_comm _ _

theorem Ends.independent {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαβ : ∀ i j, α i ≠ β j) (e f : E') :
    Independent G (η e) (η f) ↔ a e ≠ a f ∧ b e ≠ b f := by
  unfold Independent
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4] <;>
    simp only [ne_eq, hα.eq_iff, hβ.eq_iff, hαβ, (hαβ _ _).symm, not_false_iff, true_and, and_true] <;> exact and_comm

/-- The matrix of a graph gives a matrix for every bipartite subgraph. -/
theorem par_of_ends {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαβ : ∀ i j, α i ≠ β j) (hη : Function.Injective η)
    {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) :
    Par a b fun e f => parityForm G ρ ε (η e) (η f) := by
  refine ⟨⟨fun i f => ρ (α i) (η f), fun j f => ρ (β j) (η f),
    fun e i => ρ (α i) (η e) + ε (α i) (α (a e)) + ε (α i) (β (b e)),
    fun e j => ρ (β j) (η e) + ε (β j) (α (a e)) + ε (β j) (β (b e)), fun e f => ?_⟩, fun e f h1 h2 => ?_,
    fun e f h1 h2 => ?_⟩
  · have h1 := h.sum (fun x => ρ x (η e)) f
    have h2 := h.sum (fun x => ρ x (η f)) e
    have h3 := h.sum (fun x => ε x (G.src (η e)) + ε x (G.dst (η e))) f
    have h4 := h.sum (fun x => ε (α (a f)) x) e
    have h5 := h.sum (fun x => ε (β (b f)) x) e
    unfold parityForm
    linear_combination h1 + h2 + h3 + h4 + h5
  · exact parityForm_symm hε ((h.independent hα hβ hαβ e f).mpr ⟨h1, h2⟩)
  · exact parityForm_adjacent hε (hη.ne h1) fun h' => ((h.independent hα hβ hαβ e f).mp h').1 h2

end Classes

section Bipartite

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

omit [Fintype A] [Fintype B] [Fintype E] in
/-- The endpoints of the edges of a bipartite graph. -/
theorem exists_ends (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) :
    ∃ (a : E → A) (b : E → B), Ends G Sum.inl Sum.inr id a b := by
  have h : ∀ e, ∃ (i : A) (j : B), (G.src e = Sum.inl i ∧ G.dst e = Sum.inr j) ∨
      (G.src e = Sum.inr j ∧ G.dst e = Sum.inl i) := by
    intro e
    have h1 := hG e
    rcases h2 : G.src e with i | j <;> rcases h3 : G.dst e with i' | j' <;> rw [h2, h3] at h1 <;> simp at h1 ⊢
  choose a b h using h
  exact ⟨a, b, h⟩

omit [Fintype A] [Fintype B] [Fintype E] in
theorem Ends.injective {G : Graph (A ⊕ B) E} {a : E → A} {b : E → B} (h : Ends G Sum.inl Sum.inr id a b) :
    ∀ e f, a e = a f → b e = b f → e = f := by
  intro e f h1 h2
  apply G.simple
  rcases h e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h f with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> simp only [id] at h3 h4 h5 h6 <;>
    rw [h3, h4, h5, h6, h1, h2] <;> simp

omit [Fintype A] [Fintype B] [Fintype E] in
theorem Ends.degree {G : Graph (A ⊕ B) E} {a : E → A} {b : E → B} (h : Ends G Sum.inl Sum.inr id a b) (i : A) :
    degree G (Sum.inl i) = Nat.card {e // a e = i} := by
  unfold OddCrossing.degree
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [id] at h1 h2 <;> simp [h1, h2]

omit [Fintype A] [Fintype B] in
/-- The number of entries that belongs to a drawing. -/
theorem oddCard_drawing {G : Graph (A ⊕ B) E} {a : E → A} {b : E → B} (h : Ends G Sum.inl Sum.inr id a b)
    (D : AdmissibleDrawing G) {ρ : A ⊕ B → E → ZMod 2} {ε : A ⊕ B → A ⊕ B → ZMod 2}
    (hJ : ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f))) :
    oddCard a b (fun e f => parityForm G ρ ε (id e) (id f)) = 2 * independentOddCount D := by
  rw [← two_mul_independentOddCount]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨e, f⟩
  have h1 := h.independent Sum.inl_injective Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) e f
  simp only [id] at h1 ⊢
  rw [← and_assoc, ← h1]
  exact and_congr_right fun h2 => hJ e f h2

/-- **The transfer theorem of Nie**, for all bipartite graphs with classes `A` and `B`: if the local forms at the vertices of `A` are not
degenerate, then there is a linear lower bound. Nothing is required at the vertices of `B`. -/
theorem transfer (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) (p q : ℕ)
    (hq : 1 ≤ q) (h : p < Fintype.card A ∨ q < Fintype.card B)
    (hD : ∀ a : A, q + 2 ≤ degree G (Sum.inl a) →
      Detector (degree G (Sum.inl a)) (q - 1) (degree G (Sum.inl a) - q - 2)) :
    p * q * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1)) ≤
      independentOddCrossingNumber G := by
  obtain ⟨D, hDn⟩ := exists_independentOddCount G
  obtain ⟨a, b, hab⟩ := exists_ends G hG
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  have h1 := par_bound_detector (J := fun e f => parityForm G ρ ε (id e) (id f)) hab.injective (par_of_ends hab Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) Function.injective_id hε) p q h (by
      intro i hi L hL
      rw [← hab.degree] at hi
      revert L
      rw [← hab.degree]
      intro L hL
      have h2 := hD i hi L hL
      rw [Submodule.eq_bot_iff]
      have e1 : q = q - 1 + 1 := by omega
      have e2 : degree G (Sum.inl i) - q - 1 = degree G (Sum.inl i) - q - 2 + 1 := by omega
      revert h2
      generalize q - 1 = q' at e1 ⊢
      generalize degree G (Sum.inl i) - q - 2 = n' at e2 ⊢
      rw [e2]
      intro h2
      subst e1
      exact fun P hP => h2 P hP)
  rw [oddCard_drawing hab D hJ, hDn] at h1
  push_cast at h1
  linarith

end Bipartite

end OddCrossing
