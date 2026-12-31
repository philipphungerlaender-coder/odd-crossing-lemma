import OddCrossing.Form.Detectors
import OddCrossing.Transfer.Drawings

/-! Every vertex of a graph is taken once for the first and once for the second class of a bipartite graph. This gives a
lower bound for all graphs without a random choice of the classes. -/

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {V E : Type} {G : Graph V E}

/-- The endpoint of an edge of the double graph in the first class. -/
def dA (G : Graph V E) (f : E × Bool) : V := if f.2 then G.src f.1 else G.dst f.1

/-- The endpoint of an edge of the double graph in the second class. -/
def dB (G : Graph V E) (f : E × Bool) : V := if f.2 then G.dst f.1 else G.src f.1

/-- The matrix of the double graph. -/
def dJ (G : Graph V E) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2) (f g : E × Bool) : ZMod 2 :=
  parityForm G ρ ε f.1 g.1 + if dA G f = dB G g then 1 else 0

theorem double_injective (f g : E × Bool) (h1 : dA G f = dA G g) (h2 : dB G f = dB G g) : f = g := by
  obtain ⟨e, s⟩ := f
  obtain ⟨e', s'⟩ := g
  have h3 := G.loopless e
  cases s <;> cases s' <;> simp only [dA, dB, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  · rw [G.simple e e' (Or.inl ⟨h2, h1⟩)]
  · obtain rfl := G.simple e e' (Or.inr ⟨h2, h1⟩); exact absurd h2 h3
  · obtain rfl := G.simple e e' (Or.inr ⟨h1, h2⟩); exact absurd h1 h3
  · rw [G.simple e e' (Or.inl ⟨h1, h2⟩)]

/-- The matrix in terms of the endpoints in the two classes. -/
theorem parityForm_double (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2) (f g : E × Bool) :
    parityForm G ρ ε f.1 g.1 = ρ (dA G g) f.1 + ρ (dB G g) f.1 + ρ (dA G f) g.1 + ρ (dB G f) g.1 +
      (ε (dA G g) (dA G f) + ε (dA G g) (dB G f) + ε (dB G g) (dA G f) + ε (dB G g) (dB G f)) := by
  unfold parityForm dA dB
  cases f.2 <;> cases g.2 <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

theorem dJ_add {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) (f g : E × Bool) :
    dJ G ρ ε f g + dJ G ρ ε g f = (if dA G f = dA G g then 1 else 0) + if dB G f = dB G g then 1 else 0 := by
  have hδ : ∀ x y, ε x y + ε y x = 1 + if x = y then 1 else 0 := by
    intro x y
    split_ifs with h4
    · rw [h4, zmod2_add_self]; decide
    · rw [hε x y h4]; decide
  have h1 := hδ (dA G g) (dA G f)
  have h2 := hδ (dA G g) (dB G f)
  have h3 := hδ (dB G g) (dA G f)
  have h4 := hδ (dB G g) (dB G f)
  have c1 : (dA G g = dA G f) = (dA G f = dA G g) := propext eq_comm
  have c2 : (dA G g = dB G f) = (dB G f = dA G g) := propext eq_comm
  have c3 : (dB G g = dA G f) = (dA G f = dB G g) := propext eq_comm
  have c4 : (dB G g = dB G f) = (dB G f = dB G g) := propext eq_comm
  have z : ∀ x : ZMod 2, 2 * x = 0 := by decide
  unfold dJ
  rw [parityForm_double, parityForm_double ρ ε g f]
  simp only [c1, c2, c3, c4] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + h3 + h4 + z (ρ (dA G g) f.1) + z (ρ (dB G g) f.1) + z (ρ (dA G f) g.1) +
    z (ρ (dB G f) g.1) + z (if dA G f = dB G g then 1 else 0) + z (if dB G f = dA G g then 1 else 0) + z 2

/-- The conditions for the matrix are satisfied. -/
theorem par_double {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1) :
    Par (dA G) (dB G) (dJ G ρ ε) := by
  refine ⟨⟨fun i g => ρ i g.1, fun j g => ρ j g.1, fun f i => ρ i f.1 + ε i (dA G f) + ε i (dB G f),
    fun f j => ρ j f.1 + ε j (dA G f) + ε j (dB G f) + if dA G f = j then 1 else 0, fun f g => ?_⟩, fun f g h1 h2 => ?_,
    fun f g h1 h2 => ?_⟩
  · unfold dJ; rw [parityForm_double]; ring
  · have h := dJ_add (G := G) (ρ := ρ) hε f g
    rw [ite_eq_right h1, ite_eq_right h2, add_zero] at h
    linear_combination h - zmod2_add_self (dJ G ρ ε g f)
  · rw [dJ_add hε, ite_eq_left h2, ite_eq_right fun h3 => h1 (double_injective f g h2 h3), add_zero]

/-! ### The number of entries -/

theorem parityForm_self {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1)
    (hε0 : ∀ x, ε x x = 0) (e : E) : parityForm G ρ ε e e = 1 := by
  unfold parityForm
  rw [hε0, hε0]
  linear_combination hε _ _ (G.loopless e) + zmod2_add_self (ρ (G.src e) e) + zmod2_add_self (ρ (G.dst e) e)

/-- The four pairs of edges of the double graph that belong to a pair of edges. -/
theorem pair_count {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1)
    (hε0 : ∀ x, ε x x = 0) (e e' : E) :
    (∑ s : Bool, ∑ s' : Bool, if dA G (e, s) ≠ dA G (e', s') ∧ dB G (e, s) ≠ dB G (e', s') ∧
      dJ G ρ ε (e, s) (e', s') = 1 then 1 else 0) ≤
      (if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then 4 else 0) +
        if e ≠ e' ∧ ¬Independent G e e' then 1 else 0 := by
  have h1 := G.loopless e
  have h2 := G.loopless e'
  have h4 : (1 : ZMod 2) + 1 ≠ 1 := by decide
  simp only [Fintype.sum_bool, dA, dB, dJ, ite_true, Bool.false_eq_true, ite_false]
  by_cases he : e = e'
  · subst he
    have h3 := parityForm_self (G := G) (ρ := ρ) hε hε0 e
    simp [h3, h4]
  by_cases hi : Independent G e e'
  · obtain ⟨c1, c2, c3, c4⟩ := id hi
    rcases zmod2_eq (parityForm G ρ ε e e') with h3 | h3 <;> simp [c1, c2, c3, c4, h3, hi, he]
  · have h3 := G.simple e e'
    have r1 : (if Independent G e e' ∧ parityForm G ρ ε e e' = 1 then 4 else 0) = 0 := ite_eq_right fun h => hi h.1
    have r2 : (if e ≠ e' ∧ ¬Independent G e e' then 1 else 0) = 1 := ite_eq_left ⟨he, hi⟩
    rw [r1, r2, zero_add]
    unfold Independent at hi
    by_cases c1 : G.src e = G.src e'
    · have c2 : G.src e ≠ G.dst e' := fun h' => h2 (c1.symm.trans h')
      have c3 : G.dst e ≠ G.src e' := fun h' => h1 (c1.trans h'.symm)
      have c4 : G.dst e ≠ G.dst e' := fun h' => he (h3 (Or.inl ⟨c1, h'⟩))
      rcases zmod2_eq (parityForm G ρ ε e e') with h5 | h5 <;> simp [c1, c3, c4, h5, h4, h2]
    by_cases c2 : G.src e = G.dst e'
    · have c3 : G.dst e ≠ G.src e' := fun h' => he (h3 (Or.inr ⟨c2, h'⟩))
      have c4 : G.dst e ≠ G.dst e' := fun h' => h1 (c2.trans h'.symm)
      rcases zmod2_eq (parityForm G ρ ε e e') with h5 | h5 <;> simp [c2, c3, c4, h5, h4, h2.symm]
    by_cases c3 : G.dst e = G.src e'
    · have c4 : G.dst e ≠ G.dst e' := fun h' => h2 (c3.symm.trans h')
      rcases zmod2_eq (parityForm G ρ ε e e') with h5 | h5 <;> simp [c1, c2, c3, h5, h4, h2]
    by_cases c4 : G.dst e = G.dst e'
    · rcases zmod2_eq (parityForm G ρ ε e e') with h5 | h5 <;> simp [c1, c2, c4, h5, h4, h2.symm]
    exact absurd ⟨c1, c2, c3, c4⟩ hi

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem degree_eq (v : V) : degree G v = #{e | G.src e = v ∨ G.dst e = v} := by
  unfold degree
  rw [← Set.ncard_coe_finset]
  congr 1; ext e; simp

omit [Fintype V] in
/-- The number of ordered pairs of edges at a vertex. -/
theorem sum_adjacent (v : V) : (∑ e, ∑ e', if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e'
    then 1 else 0) = degree G v * (degree G v - 1) := by
  let S : Finset E := {e | G.src e = v ∨ G.dst e = v}
  have h1 : ∀ e, (∑ e', if (G.src e = v ∨ G.dst e = v) ∧ (G.src e' = v ∨ G.dst e' = v) ∧ e ≠ e' then 1 else 0) =
      if e ∈ S then degree G v - 1 else 0 := by
    intro e
    split_ifs with h
    · have h2 : G.src e = v ∨ G.dst e = v := (mem_filter.mp h).2
      rw [degree_eq, ← card_erase_of_mem h, ← card_filter]
      congr 1; ext e'
      simp only [h2, true_and, mem_filter, mem_univ, mem_erase, S]
      exact ⟨fun h' => ⟨h'.2.symm, h'.1⟩, fun h' => ⟨h'.2, h'.1.symm⟩⟩
    · apply sum_eq_zero; intro e' _
      rw [ite_eq_right]
      exact fun h' => h (mem_filter.mpr ⟨mem_univ _, h'.1⟩)
  rw [sum_congr rfl fun e _ => h1 e, ← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [degree_eq]; congr 1; ext e; simp [S]

section Degrees

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

omit [Fintype V] [Fintype E] in
/-- The edges of the double graph at a vertex. -/
theorem card_fiber (v : V) : Nat.card {f // dA G f = v} = degree G v := by
  unfold OddCrossing.degree
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨f.val.1, by
        have h := f.property
        unfold dA at h
        split_ifs at h
        · exact Or.inl h
        · exact Or.inr h⟩
      invFun := fun e => ⟨(e.val, decide (G.src e.val = v)), by
        unfold dA
        by_cases h : G.src e.val = v
        · simp [h]
        · simp [h]; exact e.property.resolve_left h⟩
      left_inv := by
        rintro ⟨⟨e, s⟩, h⟩
        apply Subtype.ext
        cases s
        · simp only [dA, Bool.false_eq_true, ite_false] at h
          have h1 : G.src e ≠ v := fun h' => G.loopless e (h'.trans h.symm)
          simp [h1]
        · simp only [dA, ite_true] at h
          simp [h]
      right_inv := fun e => rfl }

/-- Twice the number of edges is the sum of the degrees. -/
theorem sum_degree (G : Graph V E) : ∑ v, degree G v = 2 * Fintype.card E := by
  have h1 : Fintype.card (E × Bool) = ∑ v, Fintype.card {f // dA G f = v} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (dA G)).symm
  rw [Fintype.card_prod, Fintype.card_bool] at h1
  rw [mul_comm, h1]
  apply sum_congr rfl; intro v _
  rw [← card_fiber, Nat.card_eq_fintype_card]

end Degrees

end OddCrossing
