import OddCrossing.Transfer.BaseChange
import OddCrossing.Transfer.Bound
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod

/-! The transfer theorem for bipartite graphs with a matrix `J` over the field with two elements. -/

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

variable {A B E : Type}

/-- The conditions for the matrix `J` of a bipartite graph. The first one is a form of the cycle lemma. Nothing is
required for edges with a common endpoint in `B`. -/
structure Par (a : E → A) (b : E → B) (J : E → E → ZMod 2) : Prop where
  form : ∃ (wA : A → E → ZMod 2) (wB : B → E → ZMod 2) (eA : E → A → ZMod 2) (eB : E → B → ZMod 2),
    ∀ f g, J f g = wA (a f) g + wB (b f) g + eA f (a g) + eB f (b g)
  symm : ∀ f g, a f ≠ a g → b f ≠ b g → J f g = J g f
  adj : ∀ f g, f ≠ g → a f = a g → J f g + J g f = 1

/-- The conditions remain true for subgraphs. -/
theorem Par.comap {A' B' E' : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} (h : Par a b J) {a' : E' → A'}
    {b' : E' → B'} (α : A' → A) (β : B' → B) (η : E' → E) (hα : Function.Injective α) (hβ : Function.Injective β)
    (hη : Function.Injective η) (ha : ∀ e, a (η e) = α (a' e)) (hb : ∀ e, b (η e) = β (b' e)) :
    Par a' b' fun f g => J (η f) (η g) := by
  obtain ⟨wA, wB, eA, eB, h1⟩ := h.form
  refine ⟨⟨fun i g => wA (α i) (η g), fun j g => wB (β j) (η g), fun f i => eA (η f) (α i), fun f j => eB (η f) (β j),
    fun f g => ?_⟩, fun f g hf hg => ?_, fun f g hfg hf => ?_⟩
  · rw [h1, ha, ha, hb, hb]
  · exact h.symm _ _ (by rw [ha, ha]; exact hα.ne hf) (by rw [hb, hb]; exact hβ.ne hg)
  · exact h.adj _ _ (hη.ne hfg) (by rw [ha, ha, hf])

variable [Fintype A] [Fintype B] [Fintype E]

/-- The number of ordered pairs of edges without a common endpoint with entry one. -/
def oddCard (a : E → A) (b : E → B) (J : E → E → ZMod 2) : ℕ :=
  Nat.card {fg : E × E // a fg.1 ≠ a fg.2 ∧ b fg.1 ≠ b fg.2 ∧ J fg.1 fg.2 = 1}

/-- The transfer theorem with defects. -/
theorem par_bound {a : E → A} {b : E → B} (hinj : ∀ f g, a f = a g → b f = b g → f = g) {J : E → E → ZMod 2}
    (hJ : Par a b J) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B)
    (hdeg : ∀ i, q + 1 ≤ Nat.card {g // a g = i}) (δ : A → ℕ)
    (hδ : ∀ i, ∀ L : Fin (Nat.card {g // a g = i}) → Fin (Nat.card {g // a g = i}) → Prop, IsTournament L →
      finrank (RatFun (Fin (Nat.card {g // a g = i})))
        (radical var L q (Nat.card {g // a g = i} - q - 1)) ≤ δ i) :
    2 * ((p * q : ℤ) * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B +
      (p + 1) * (q + 1)) - p * ∑ i, (δ i : ℤ)) ≤ oddCard a b J := by
  obtain ⟨wA, wB, eA, eB, h1⟩ := hJ.form
  let φ : ZMod 2 →+* RatFun (A ⊕ B) := algebraMap _ _
  have hφ : Function.Injective φ := φ.injective
  have hvar : Function.Injective (var : A ⊕ B → RatFun (A ⊕ B)) :=
    (IsFractionRing.injective (MvPolynomial (A ⊕ B) (ZMod 2)) (RatFun (A ⊕ B))).comp (MvPolynomial.X_injective)
  let F : Frame A B E (RatFun (A ⊕ B)) :=
    { a := a, b := b, t := fun i => var (Sum.inl i), s := fun j => var (Sum.inr j)
      J := fun f g => φ (J f g), wA := fun i g => φ (wA i g), wB := fun j g => φ (wB j g), p := p, q := q }
  have hF : F.Valid :=
    { inj := hinj
      t_inj := hvar.comp Sum.inl_injective
      s_inj := hvar.comp Sum.inr_injective
      symm := fun f g hf hg => congrArg φ (hJ.symm f g hf hg)
      pot := by
        intro z hz hz' f
        have h2 : ∑ g, φ (eA f (a g)) * z g = 0 := by
          rw [← sum_fiberwise univ a]
          apply sum_eq_zero; intro i _
          rw [sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2], ← mul_sum]
          rw [show ∑ g with a g = i, z g = 0 from hz i, mul_zero]
        have h3 : ∑ g, φ (eB f (b g)) * z g = 0 := by
          rw [← sum_fiberwise univ b]
          apply sum_eq_zero; intro j _
          rw [sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2], ← mul_sum]
          rw [show ∑ g with b g = j, z g = 0 from hz' j, mul_zero]
        have h4 : ∀ g, φ (J f g) * z g = φ (wA (a f) g) * z g + φ (wB (b f) g) * z g + φ (eA f (a g)) * z g +
            φ (eB f (b g)) * z g := by
          intro g; rw [h1]; simp only [map_add, add_mul]
        change ∑ g, φ (J f g) * z g = ∑ g, φ (wA (a f) g) * z g + ∑ g, φ (wB (b f) g) * z g
        rw [sum_congr rfl fun g _ => h4 g, sum_add_distrib, sum_add_distrib, sum_add_distrib, h2, h3, add_zero, add_zero] }
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hJ1 : ∀ f g, F.J f g = 1 ↔ J f g = 1 := by
    intro f g
    exact ⟨fun h' => hφ (h'.trans (map_one φ).symm), fun h' => by change φ (J f g) = 1; rw [h', map_one]⟩
  have hdeg' : ∀ i, F.q + 1 ≤ (univ.filter fun g => F.a g = i).card := by
    intro i; rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hdeg i
  have h5 := F.card_cross hF h hdeg'
  -- the local spaces
  have h6 : ∀ i, finrank (RatFun (A ⊕ B)) (F.loc i) ≤ δ i := by
    intro i
    refine (F.finrank_loc_le hF (fun f g => ?_) i (hdeg i)).trans ?_
    · rcases h01 (J f g) with h7 | h7
      · left; change φ (J f g) = 0; rw [h7, map_zero]
      · right; exact (hJ1 f g).mpr h7
    let e : Fin (Nat.card {g // a g = i}) ≃ {g // a g = i} := (Finite.equivFin _).symm
    let L : Fin (Nat.card {g // a g = i}) → Fin (Nat.card {g // a g = i}) → Prop :=
      fun k l => J (e k).val (e l).val = 1
    have hL : IsTournament L := by
      intro k l hkl
      have h7 := hJ.adj (e k).val (e l).val (fun h' => hkl (e.injective (Subtype.ext h')))
        ((e k).property.trans (e l).property.symm)
      change J _ _ = 1 ↔ ¬J _ _ = 1
      rcases h01 (J (e k).val (e l).val) with h8 | h8 <;> rcases h01 (J (e l).val (e k).val) with h9 | h9 <;>
        rw [h8, h9] at h7 ⊢ <;> revert h7 <;> decide
    refine le_trans ?_ (hδ i L hL)
    have h8 := finrank_radical_var (V := A ⊕ B) (fun k => Sum.inr (b (e k).val)) (by
      intro k l hkl
      exact e.injective (Subtype.ext (hinj _ _ ((e k).property.trans (e l).property.symm) (Sum.inr_injective hkl))))
      L q (Nat.card {g // a g = i} - q - 1)
    refine le_trans (le_of_eq ?_) h8
    have h9 := radical_reindex e (fun g : {g // F.a g = i} => F.y g.val) (fun f g => F.J f.val g.val = 1) q
      (Nat.card {g // a g = i} - q - 1)
    have h10 : (fun k l => F.J (e k).val (e l).val = 1) = L := by
      funext k l; exact propext (hJ1 _ _)
    rw [h10] at h9
    rw [← h9]; rfl
  have h7 : ∑ i, (finrank (RatFun (A ⊕ B)) (F.loc i) : ℤ) ≤ ∑ i, (δ i : ℤ) :=
    sum_le_sum fun i _ => by exact_mod_cast h6 i
  have h8 : Nat.card F.Cross = oddCard a b J := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨f, g⟩
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    change φ (J f g) ≠ 0 ↔ J f g = 1
    rcases h01 (J f g) with h9 | h9 <;> rw [h9] <;> simp
  rw [h8] at h5
  have h9 := mul_le_mul_of_nonneg_left h7 (Int.natCast_nonneg p)
  refine le_trans ?_ h5
  change _ ≤ 2 * ((p * q : ℤ) * _ - p * _)
  linarith

/-- A bipartite graph has at most `m n` edges. -/
theorem card_edges_le {a : E → A} {b : E → B} (hinj : ∀ f g, a f = a g → b f = b g → f = g) :
    Fintype.card E ≤ Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective (fun e => (a e, b e)) fun f g h =>
    hinj f g (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The transfer theorem with defects. There is no condition at the vertices of small degree. -/
theorem par_bound_defects {a : E → A} {b : E → B} (hinj : ∀ f g, a f = a g → b f = b g → f = g)
    {J : E → E → ZMod 2} (hJ : Par a b J) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) (δ : A → ℕ)
    (hD : ∀ i, q + 2 ≤ Nat.card {g // a g = i} → ∀ L : Fin (Nat.card {g // a g = i}) →
      Fin (Nat.card {g // a g = i}) → Prop, IsTournament L →
      finrank (RatFun (Fin (Nat.card {g // a g = i})))
        (radical (var : _ → RatFun (Fin (Nat.card {g // a g = i}))) L q (Nat.card {g // a g = i} - q - 1)) ≤ δ i) :
    2 * ((p * q : ℤ) * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B +
      (p + 1) * (q + 1)) - p * ∑ i, (δ i : ℤ)) ≤ oddCard a b J := by
  have hpq : (0 : ℤ) ≤ p * q := by positivity
  have hpδ : ∀ S : Finset A, (0 : ℤ) ≤ p * ∑ i ∈ S, (δ i : ℤ) := fun S =>
    mul_nonneg (Int.natCast_nonneg p) (sum_nonneg fun _ _ => Int.natCast_nonneg _)
  have h0 : (0 : ℤ) ≤ oddCard a b J := Int.natCast_nonneg _
  have hE : (Fintype.card E : ℤ) ≤ Fintype.card A * Fintype.card B := by exact_mod_cast card_edges_le hinj
  -- the trivial cases
  by_cases hcase : p + 2 ≤ Fintype.card A ∧ q + 2 ≤ Fintype.card B
  swap
  · have h1 : ((Fintype.card A : ℤ) - (p + 1)) * (Fintype.card B - (q + 1)) ≤ 0 := by
      rcases Nat.lt_or_ge (Fintype.card A) (p + 2) with h2 | h2
      · rcases Nat.lt_or_ge q (Fintype.card B) with h3 | h3
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        · have : (Fintype.card A : ℤ) - (p + 1) = 0 := by omega
          rw [this, zero_mul]
      · have h3 : Fintype.card B < q + 2 := by by_contra h4; exact hcase ⟨h2, by omega⟩
        rcases Nat.lt_or_ge p (Fintype.card A) with h4 | h4
        · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        · omega
    have h2 : (Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1) ≤ 0 := by
      nlinarith
    have := mul_nonpos_of_nonneg_of_nonpos hpq h2
    have := hpδ univ
    linarith
  -- subsets of `A`
  have key : ∀ n : ℕ, ∀ S : Finset A, S.card = n → p + 1 ≤ S.card →
      2 * ((p * q : ℤ) * ((Fintype.card {g // a g ∈ S} : ℤ) - (q + 1) * S.card - (p + 1) * Fintype.card B +
        (p + 1) * (q + 1)) - p * ∑ i ∈ S, (δ i : ℤ)) ≤ oddCard a b J := by
    intro n
    induction n with
    | zero => intro S hS h1; omega
    | succ n ih =>
      intro S hS h1
      let a' : {g // a g ∈ S} → {i // i ∈ S} := fun g => ⟨a g.val, g.property⟩
      let b' : {g // a g ∈ S} → B := fun g => b g.val
      have hinj' : ∀ f g, a' f = a' g → b' f = b' g → f = g := fun f g hf hg =>
        Subtype.ext (hinj _ _ (congrArg Subtype.val hf) hg)
      have hfib : ∀ i : {i // i ∈ S}, Nat.card {g // a' g = i} = Nat.card {g // a g = i.val} := by
        intro i
        apply Nat.card_congr
        exact { toFun := fun g => ⟨g.val.val, congrArg Subtype.val g.property⟩
                invFun := fun g => ⟨⟨g.val, by rw [g.property]; exact i.property⟩, Subtype.ext g.property⟩
                left_inv := fun g => rfl
                right_inv := fun g => rfl }
      by_cases hdeg : ∀ i ∈ S, q + 2 ≤ Nat.card {g // a g = i}
      · -- all degrees are large
        have hJ' : Par a' b' fun f g => J f.val g.val :=
          hJ.comap Subtype.val id Subtype.val Subtype.val_injective Function.injective_id Subtype.val_injective
            (fun _ => rfl) fun _ => rfl
        have h2 := par_bound hinj' hJ' p q (by rw [Fintype.card_coe]; left; omega)
          (fun i => by rw [hfib]; have := hdeg i.val i.property; omega) (fun i => δ i.val) (by
            intro i
            rw [hfib i]
            exact hD i.val (hdeg i.val i.property))
        rw [Fintype.card_coe] at h2
        have h3 : oddCard a' b' (fun f g => J f.val g.val) ≤ oddCard a b J := by
          apply Nat.card_le_card_of_injective (fun fg => ⟨(fg.val.1.val, fg.val.2.val),
            fun h' => fg.property.1 (Subtype.ext h'), fg.property.2.1, fg.property.2.2⟩)
          intro fg fg' h'
          have h4 := congrArg Subtype.val h'
          exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h4)) (Subtype.ext (congrArg Prod.snd h4)))
        have h4 : (oddCard a' b' (fun f g => J f.val g.val) : ℤ) ≤ oddCard a b J := by exact_mod_cast h3
        have h5 : ∑ i : {i // i ∈ S}, (δ i.val : ℤ) = ∑ i ∈ S, (δ i : ℤ) := sum_coe_sort S fun i => (δ i : ℤ)
        rw [h5] at h2
        exact h2.trans h4
      · -- remove a vertex of small degree
        push Not at hdeg
        obtain ⟨i, hi, hdi⟩ := hdeg
        have hcard : (S.erase i).card = n := by rw [card_erase_of_mem hi, hS]; rfl
        have h2 : Fintype.card {g // a g ∈ S} = Fintype.card {g // a g ∈ S.erase i} + Nat.card {g // a g = i} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
            ← card_union_of_disjoint]
          · congr 1; ext g
            simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase]
            constructor
            · intro h'; by_cases h'' : a g = i
              · exact Or.inr h''
              · exact Or.inl ⟨h'', h'⟩
            · rintro (h' | h')
              · exact h'.2
              · rw [h']; exact hi
          · rw [disjoint_left]
            intro g hg hg'
            exact (mem_erase.mp (mem_filter.mp hg).2).1 (mem_filter.mp hg').2
        rcases Nat.lt_or_ge (S.erase i).card (p + 1) with h3 | h3
        · -- the bound is trivial
          have h4 : S.card = p + 1 := by omega
          have h5 : Fintype.card {g // a g ∈ S} ≤ S.card * Fintype.card B := by
            have := card_edges_le hinj'
            rwa [Fintype.card_coe] at this
          have h6 : (Fintype.card {g // a g ∈ S} : ℤ) ≤ S.card * Fintype.card B := by exact_mod_cast h5
          have h7 : (Fintype.card {g // a g ∈ S} : ℤ) - (q + 1) * S.card - (p + 1) * Fintype.card B +
              (p + 1) * (q + 1) ≤ 0 := by
            rw [h4] at h6 ⊢; push_cast at h6 ⊢; linarith
          have := mul_nonpos_of_nonneg_of_nonpos hpq h7
          have := hpδ S
          linarith
        · have h4 := ih (S.erase i) hcard h3
          refine le_trans ?_ h4
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sub_le_sub
          · apply mul_le_mul_of_nonneg_left _ hpq
            rw [h2, hcard, hS]
            push_cast
            have : (Nat.card {g // a g = i} : ℤ) ≤ q + 1 := by
              exact_mod_cast (by omega : Nat.card {g // a g = i} ≤ q + 1)
            linarith
          · apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg p)
            exact sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun _ _ _ => Int.natCast_nonneg _
  have h1 := key _ univ rfl (by rw [card_univ]; omega)
  rw [card_univ] at h1
  have h2 : Fintype.card {g // a g ∈ (univ : Finset A)} = Fintype.card E :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => mem_univ _)
  rwa [h2] at h1

/-- The transfer theorem without defects. -/
theorem par_bound_detector {a : E → A} {b : E → B} (hinj : ∀ f g, a f = a g → b f = b g → f = g)
    {J : E → E → ZMod 2} (hJ : Par a b J) (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B)
    (hD : ∀ i, q + 2 ≤ Nat.card {g // a g = i} → ∀ L : Fin (Nat.card {g // a g = i}) →
      Fin (Nat.card {g // a g = i}) → Prop, IsTournament L →
      radical (var : _ → RatFun (Fin (Nat.card {g // a g = i}))) L q (Nat.card {g // a g = i} - q - 1) = ⊥) :
    2 * ((p * q : ℤ) * ((Fintype.card E : ℤ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B +
      (p + 1) * (q + 1))) ≤ oddCard a b J := by
  have h1 := par_bound_defects hinj hJ p q h (fun _ => 0) fun i hi L hL => by rw [hD i hi L hL, finrank_bot]
  simpa using h1

end OddCrossing
