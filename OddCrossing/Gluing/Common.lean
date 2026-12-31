import OddCrossing.Gluing.Cluster

/-! **Two parts with one common vertex.** The vertices outside the cluster `H` are `R` and one vertex `none`. The number of this vertex
tends to zero, but more slowly than the numbers of the cluster. Then the local form falls apart into the local form without the cluster,
the local form of the cluster together with the vertex `none`, and the pairing between the cluster and `R`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix PowerSeries
open scoped Classical BigOperators

namespace OddCrossing

theorem ne_of_mem_erase_any {A : Type} {inst : DecidableEq A} {S : Finset A} {a b : A} (h : b ∈ @Finset.erase A inst S a) :
    b ≠ a := (@Finset.mem_erase A inst b a S).mp h |>.1

theorem sum_erase_add_self {A : Type} [Fintype A] {inst : DecidableEq A} (f : A → ℕ) (a : A) :
    ∑ b ∈ @Finset.erase A inst univ a, f b + f a = ∑ b, f b := sum_erase_add univ f (mem_univ a)

theorem prod_erase_ite {A F : Type} [Fintype A] [CommMonoid F] {inst : DecidableEq A} (f : A → F) (a : A) :
    ∏ b ∈ @Finset.erase A inst univ a, f b = ∏ b, if b = a then 1 else f b := by
  rw [← prod_erase_mul univ (fun b => if b = a then 1 else f b) (mem_univ a), ite_eq_left rfl, mul_one]
  exact prod_congr rfl fun b hb => by rw [ite_eq_right (ne_of_mem_erase_any hb)]

/-- A product over all elements of an option type except one. -/
theorem prod_erase_some {A F : Type} [Fintype A] [CommMonoid F] {inst : DecidableEq (Option A)} {inst' : DecidableEq A}
    (f : Option A → F) (a : A) : ∏ b ∈ @Finset.erase _ inst univ (some a), f b =
      f none * ∏ b ∈ @Finset.erase _ inst' univ a, f (some b) := by
  rw [prod_erase_ite, prod_erase_ite, Fintype.prod_option, ite_eq_right (by simp)]
  congr 1
  exact prod_congr rfl fun b _ => by simp only [Option.some.injEq]

theorem prod_erase_none {A F : Type} [Fintype A] [CommMonoid F] {inst : DecidableEq (Option A)}
    (f : Option A → F) : ∏ b ∈ @Finset.erase _ inst univ none, f b = ∏ b, f (some b) := by
  rw [prod_erase_ite, Fintype.prod_option, ite_eq_left rfl, one_mul]
  exact prod_congr rfl fun b _ => by rw [ite_eq_right (by simp)]

section Glue

variable {F R H : Type} [Field F] [Fintype R] [Fintype H]

/-- The sizes of the numbers. -/
def glueScale : Option R ⊕ H → ℕ := Sum.elim (fun u => u.elim 2 fun _ => 0) fun _ => 4

theorem glueScale_some (u : R) : glueScale (Sum.inl (some u) : Option R ⊕ H) = 0 := rfl

theorem glueScale_none : glueScale (Sum.inl none : Option R ⊕ H) = 2 := rfl

theorem glueScale_inr (p : H) : glueScale (Sum.inr p : Option R ⊕ H) = 4 := rfl

/-- The numbers without the powers of the variable. -/
def glueValue (x : R → F) (s : H → F) : Option R ⊕ H → F := Sum.elim (fun u => u.elim 1 x) fun p => (s p)⁻¹

theorem scaleSum_glue_inl_some (u : R) : scaleSum (glueScale (R := R) (H := H)) (Sum.inl (some u)) = 0 := by
  rw [scaleSum]
  exact sum_eq_zero fun w _ => Nat.zero_min _

theorem scaleSum_glue_inl_none : scaleSum (glueScale (R := R) (H := H)) (Sum.inl none) = 2 * Fintype.card H := by
  have h1 := sum_erase_add_self (inst := fun a b => Classical.propDecidable (a = b)) (fun w : Option R ⊕ H => min (glueScale (Sum.inl none : Option R ⊕ H)) (glueScale w)) (Sum.inl none)
  rw [Fintype.sum_sum_type, Fintype.sum_option] at h1
  simp only [glueScale, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, min_self, Nat.min_zero, sum_const_zero,
    show min 2 4 = 2 from rfl, sum_const, card_univ, smul_eq_mul] at h1
  rw [scaleSum]
  simp only [glueScale, Sum.elim_inl, Option.elim_none]
  omega

theorem scaleSum_glue_inr (p : H) : scaleSum (glueScale (R := R) (H := H)) (Sum.inr p) + 2 = 4 * Fintype.card H := by
  have h1 := sum_erase_add_self (inst := fun a b => Classical.propDecidable (a = b)) (fun w : Option R ⊕ H => min (glueScale (Sum.inr p : Option R ⊕ H)) (glueScale w)) (Sum.inr p)
  rw [Fintype.sum_sum_type, Fintype.sum_option] at h1
  simp only [glueScale, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, min_self, Nat.min_zero, sum_const_zero,
    show min 4 2 = 2 from rfl, sum_const, card_univ, smul_eq_mul] at h1
  rw [scaleSum]
  simp only [glueScale, Sum.elim_inr]
  omega

/-- The differences in the limit. -/
def glueDiff (x : R → F) (s : H → F) (v w : Option R ⊕ H) : F :=
  0 ^ (glueScale v - glueScale w) * glueValue x s v - 0 ^ (glueScale w - glueScale v) * glueValue x s w

variable {x : R → F} {s : H → F}

theorem glueDiff_inl_inl {u w : Option R} (h : u ≠ w) : glueDiff x s (Sum.inl u) (Sum.inl w) = withZero x u - withZero x w := by
  rcases u with _ | u <;> rcases w with _ | w <;> simp [glueDiff, glueScale, glueValue, withZero] at h ⊢

theorem glueDiff_inl_inr (u : Option R) (p : H) : glueDiff x s (Sum.inl u) (Sum.inr p) = u.elim 1 x := by
  rcases u with _ | u <;> simp [glueDiff, glueScale, glueValue]

theorem glueDiff_inr_inl (p : H) (u : Option R) : glueDiff x s (Sum.inr p) (Sum.inl u) = -u.elim 1 x := by
  rcases u with _ | u <;> simp [glueDiff, glueScale, glueValue]

theorem glueDiff_inr_inr (p q : H) : glueDiff x s (Sum.inr p) (Sum.inr q) = (s p)⁻¹ - (s q)⁻¹ := by
  simp [glueDiff, glueScale, glueValue]

theorem glueDiff_ne (hx : Function.Injective (withZero x)) (hs : Function.Injective (withZero s)) {v w : Option R ⊕ H}
    (h : v ≠ w) : glueDiff x s v w ≠ 0 := by
  have hx0 : ∀ u, x u ≠ 0 := fun u hu => by
    have := hx (a₁ := some u) (a₂ := none) hu
    simp at this
  have hx1 : ∀ u : Option R, u.elim 1 x ≠ 0 := by
    intro u; rcases u with _ | u
    · exact one_ne_zero
    · exact hx0 u
  rcases v with u | p <;> rcases w with w | q
  · have h1 : u ≠ w := fun h' => h (congrArg _ h')
    rw [glueDiff_inl_inl h1, sub_ne_zero]
    exact hx.ne h1
  · rw [glueDiff_inl_inr]; exact hx1 u
  · rw [glueDiff_inr_inl]; exact neg_ne_zero.mpr (hx1 w)
  · rw [glueDiff_inr_inr, sub_ne_zero]
    intro h1
    have h2 : s p = s q := inv_injective h1
    have h3 := hs (a₁ := some p) (a₂ := some q) h2
    exact h (congrArg _ (Option.some_injective _ h3))

/-- The weights in the limit. -/
def glueWeight (x : R → F) (s : H → F) (v : Option R ⊕ H) : F := constantCoeff (scaleWeight glueScale (glueValue x s) v)

theorem glueWeight_eq (v : Option R ⊕ H) : glueWeight x s v =
    ∏ w ∈ @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) univ v, (glueDiff x s v w)⁻¹ :=
  constantCoeff_scaleWeight v

theorem glueWeight_inl (u : Option R) : glueWeight x s (Sum.inl u) =
    nodeWeight (withZero x) u * ((u.elim 1 x) ^ Fintype.card H)⁻¹ := by
  rw [glueWeight_eq, erase_inl, prod_disjSum, nodeWeight, ← prod_inv_distrib]
  congr 1
  · exact prod_congr rfl fun w hw => by rw [glueDiff_inl_inl (ne_of_mem_erase_any hw).symm]
  · rw [prod_congr rfl fun p _ => by rw [glueDiff_inl_inr], prod_const, card_univ, inv_pow]

theorem glueWeight_inr (p : H) : glueWeight x s (Sum.inr p) =
    -nodeWeight (withZero x) none * nodeWeight (fun q => (s q)⁻¹) p := by
  rw [glueWeight_eq, erase_inr, prod_disjSum, nodeWeight, nodeWeight, ← prod_inv_distrib, ← prod_inv_distrib]
  congr 1
  · rw [Fintype.prod_option, prod_erase_none, glueDiff_inr_inl, Option.elim_none, inv_neg, inv_one, neg_one_mul]
    congr 1
    refine prod_congr rfl fun u _ => ?_
    rw [glueDiff_inr_inl]
    simp [withZero]
  · exact prod_congr rfl fun q _ => by rw [glueDiff_inr_inr]

/-- The weights for the inverse numbers. -/
theorem nodeWeight_inv (hs0 : ∀ p, s p ≠ 0) (p : H) : nodeWeight (fun q => (s q)⁻¹) p =
    (-1) ^ (Fintype.card H - 1) * (∏ q, s q) * s p ^ (Fintype.card H - 1) * nodeWeight (withZero s) (some p) := by
  have h2 : ∀ q, (s p)⁻¹ - (s q)⁻¹ = -1 * (s p * s q)⁻¹ * (s p - s q) := by
    intro q
    have := hs0 p; have := hs0 q
    field_simp; ring
  have h3 := mul_prod_erase univ s (mem_univ p)
  have h4 : (#(univ.erase p) : ℕ) = Fintype.card H - 1 := by rw [card_erase_of_mem (mem_univ p), card_univ]
  rw [nodeWeight, nodeWeight, prod_erase_some, prod_congr rfl fun q _ => h2 q, prod_mul_distrib,
    prod_mul_distrib, prod_const, prod_inv_distrib, prod_mul_distrib, prod_const, h4, ← h3]
  have h5 : (-1 : F) ^ (Fintype.card H - 1) * (-1) ^ (Fintype.card H - 1) = 1 := by rw [← mul_pow]; simp
  have h6 : ((-1 : F) ^ (Fintype.card H - 1))⁻¹ = (-1) ^ (Fintype.card H - 1) := inv_eq_of_mul_eq_one_left h5
  simp only [withZero, Option.elim_some, Option.elim_none, sub_zero, mul_inv, h6, inv_inv]
  have := hs0 p
  field_simp

theorem nodeWeight_withZero_none : nodeWeight (withZero s) none = ((-1) ^ Fintype.card H * ∏ q, s q)⁻¹ := by
  rw [nodeWeight, prod_erase_none]
  congr 1
  simp only [withZero, Option.elim_some, Option.elim_none, zero_sub]
  rw [prod_neg]
  simp

/-- The pairs of exponents that are used: the polynomials without the cluster, the two sides of the pairing, and the polynomials
for the cluster. -/
abbrev GlueIndex (i k j m : ℕ) : Type := ClusterIndex i k j m ⊕ (Fin i × Fin j)

section Index

variable {i k j m : ℕ}

/-- The degree in the first variable. -/
def gdeg1 : GlueIndex i k j m → ℕ := Sum.elim deg1 fun s => s.1

/-- The degree in the second variable. -/
def gdeg2 : GlueIndex i k j m → ℕ := Sum.elim deg2 fun s => s.2

/-- The power of the variable for a pair of exponents. -/
def gshift : GlueIndex i k j m → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun s => 4 * (i - s.1) - 1) fun s => 4 * (j - s.1) - 1))
    fun s => 4 * (i - s.1) + 4 * (j - s.2) - 4

theorem gdeg1_lt (s : GlueIndex i k j m) : gdeg1 s < m + i := by
  rcases s with s | s
  · exact deg1_lt s
  · have := s.1.isLt; simp only [gdeg1, Sum.elim_inr]; omega

theorem gdeg2_lt (s : GlueIndex i k j m) : gdeg2 s < k + j := by
  rcases s with s | s
  · exact deg2_lt s
  · have := s.2.isLt; simp only [gdeg2, Sum.elim_inr]; omega

/-- The inequalities for the exponents of the seven kinds of arcs. -/
def GlueOK (T c α β : ℕ) : Prop := 2 * T ≤ c + 2 * β ∧ 2 * T ≤ c + 2 * α ∧ 4 * T ≤ c + 4 * β + 2 ∧ 4 * T ≤ c + 4 * α + 2 ∧
  6 * T ≤ c + 2 * α + 4 * β + 4 ∧ 6 * T ≤ c + 4 * α + 2 * β + 4 ∧ 8 * T ≤ c + 4 * α + 4 * β + 8

theorem glueOK_index {T : ℕ} (hT : T = i + j) (s t : GlueIndex i k j m) :
    GlueOK T (gshift s + gshift t) (gdeg1 t + gdeg2 s) (gdeg2 t + gdeg1 s) := by
  unfold GlueOK
  rcases s with (s | s | s) | s <;> rcases t with (t | t | t) | t <;>
    simp only [gdeg1, gdeg2, gshift, deg1, deg2, Sum.elim_inl, Sum.elim_inr] <;>
    have h1 := s.1.isLt <;> have h2 := s.2.isLt <;> have h3 := t.1.isLt <;> have h4 := t.2.isLt <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem glue_order {T c α β : ℕ} (hT : Fintype.card H = T) (h : GlueOK T c α β) (v w : Option R ⊕ H) (hvw : v ≠ w) :
    scaleSum (glueScale (R := R) (H := H)) v + scaleSum (glueScale (R := R) (H := H)) w ≤
      c + α * glueScale v + β * glueScale w + min (glueScale v) (glueScale w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases v with (_ | u) | p <;> rcases w with (_ | w) | q
  · exact absurd rfl hvw
  · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
  · have h9 := scaleSum_glue_inr (R := R) q
    rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
  · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
  · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some]; omega
  · have h9 := scaleSum_glue_inr (R := R) q
    rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
  · have h9 := scaleSum_glue_inr (R := R) p
    rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
  · have h9 := scaleSum_glue_inr (R := R) p
    rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
  · have h8 := scaleSum_glue_inr (R := R) p
    have h9 := scaleSum_glue_inr (R := R) q
    rw [glueScale_inr, glueScale_inr]; omega

end Index

section Limit

variable (x s) in
/-- A term of the limit. -/
def glueTerm (c α β : ℕ) (v w : Option R ⊕ H) : F :=
  0 ^ (c + α * glueScale v + β * glueScale w + min (glueScale v) (glueScale w) - (scaleSum glueScale v + scaleSum glueScale w)) *
    (glueWeight x s v * glueWeight x s w * glueDiff x s v w * (glueValue x s v ^ α * glueValue x s w ^ β))

variable {L : Option R ⊕ H → Option R ⊕ H → Prop}

theorem glue_entry (c α β : ℕ) : constantCoeff (scaleEntry glueScale (glueValue x s) L c α β) =
    ∑ v, ∑ w, if v ≠ w ∧ L v w then glueTerm x s c α β v w else 0 := by
  refine (constantCoeff_scaleEntry c α β).trans (sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_)
  by_cases h : v ≠ w ∧ L v w
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- The arcs between the vertices outside the cluster. -/
theorem glueTerm_outer {T α β : ℕ} (hT : Fintype.card H = T) {u w : Option R} (h : u ≠ w) (hx0 : ∀ u, x u ≠ 0) :
    glueTerm x s 0 (T + α) (T + β) (Sum.inl u) (Sum.inl w) = nodeWeight (withZero x) u * nodeWeight (withZero x) w *
      (withZero x u - withZero x w) * (withZero x u ^ α * withZero x w ^ β) := by
  have h2 : ∀ n : ℕ, (0 : F) ^ (2 * n) = 0 ^ n := fun n => by rw [pow_mul, zero_pow two_ne_zero]
  rw [glueTerm, glueDiff_inl_inl h, glueWeight_inl, glueWeight_inl, hT]
  rcases u with _ | u <;> rcases w with _ | w
  · exact absurd rfl h
  · have := hx0 w
    rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none, hT,
      show 0 + (T + α) * 2 + (T + β) * 0 + min 2 0 - (2 * T + 0) = 2 * α by omega, h2]
    simp only [withZero, glueValue, Sum.elim_inl, Option.elim_none, Option.elim_some, one_pow, pow_add]
    field_simp
  · have := hx0 u
    rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none, hT,
      show 0 + (T + α) * 0 + (T + β) * 2 + min 0 2 - (0 + 2 * T) = 2 * β by omega, h2]
    simp only [withZero, glueValue, Sum.elim_inl, Option.elim_none, Option.elim_some, one_pow, pow_add]
    field_simp
  · have := hx0 u; have := hx0 w
    rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some, glueScale_some, glueScale_some,
      show 0 + (T + α) * 0 + (T + β) * 0 + min 0 0 - (0 + 0) = 0 by omega, pow_zero]
    simp only [withZero, glueValue, Sum.elim_inl, Option.elim_some, pow_add]
    field_simp

/-- The name of a vertex of the cluster or of the vertex `none`. -/
def innerName : Option H → Option R ⊕ H := fun a => a.elim (Sum.inl none) Sum.inr

/-- The arcs in the cluster and the arcs between the cluster and the vertex `none`. -/
theorem glueTerm_inner {T α β α' β' : ℕ} (hT : Fintype.card H = T) (hα : α + α' + 2 = T) (hβ : β + β' + 2 = T)
    {a b : Option H} (h : a ≠ b) (hs0 : ∀ p, s p ≠ 0) :
    glueTerm x s (4 * α' + 4 * β' + 8) α β (innerName a) (innerName b) =
      -(nodeWeight (withZero x) none * ∏ q, s q) ^ 2 * (nodeWeight (withZero s) a * nodeWeight (withZero s) b *
        (withZero s a - withZero s b) * (withZero s a ^ α' * withZero s b ^ β')) := by
  have h2 : ∀ n : ℕ, (0 : F) ^ (2 * n) = 0 ^ n := fun n => by rw [pow_mul, zero_pow two_ne_zero]
  have hP : ∏ q, s q ≠ 0 := prod_ne_zero_iff.mpr fun q _ => hs0 q
  obtain ⟨σ, hσ⟩ : ∃ σ : F, σ = (-1) ^ (T - 1) := ⟨_, rfl⟩
  have hsgn : σ * σ = 1 := by rw [hσ, ← mul_pow]; simp
  have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hsgn; exact zero_ne_one hsgn
  have hσ1 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left hsgn
  have hsgn2 : (-1 : F) ^ T = -σ := by
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [hσ, pow_succ, Nat.add_sub_cancel]; ring
  have e1 : ∀ p, nodeWeight (fun q => (s q)⁻¹) p = σ * (∏ q, s q) * s p ^ (T - 1) * nodeWeight (withZero s) (some p) := by
    intro p; rw [nodeWeight_inv hs0, hT, hσ]
  have e2 : nodeWeight (withZero s) none = -σ * (∏ q, s q)⁻¹ := by
    rw [nodeWeight_withZero_none, hT, hsgn2, mul_inv, inv_neg, hσ1]
  have g1 : glueWeight x s (Sum.inl none) = nodeWeight (withZero x) none := by
    rw [glueWeight_inl, Option.elim_none, one_pow, inv_one, mul_one]
  have g2 : ∀ p, glueWeight x s (Sum.inr p) = -nodeWeight (withZero x) none *
      (σ * (∏ q, s q) * s p ^ (T - 1) * nodeWeight (withZero s) (some p)) := fun p => by rw [glueWeight_inr, e1]
  generalize ∏ q, s q = P at *
  generalize nodeWeight (withZero x) none = Λ at *
  have e3 : ∀ q, s q ^ (T - 1) * (s q)⁻¹ ^ β = s q ^ β' * s q := by
    intro q
    have := hs0 q
    rw [show T - 1 = β + β' + 1 by omega, pow_add, pow_add, pow_one, inv_pow]
    field_simp
  have e4 : ∀ q, s q ^ (T - 1) * (s q)⁻¹ ^ α = s q ^ α' * s q := by
    intro q
    have := hs0 q
    rw [show T - 1 = α + α' + 1 by omega, pow_add, pow_add, pow_one, inv_pow]
    field_simp
  rcases a with _ | p <;> rcases b with _ | q <;> simp only [innerName, Option.elim_none, Option.elim_some]
  · exact absurd rfl h
  · have h3 := scaleSum_glue_inr (R := R) q
    rw [glueTerm, glueDiff_inl_inr, g1, g2, scaleSum_glue_inl_none, glueScale_none, glueScale_inr,
      show 4 * α' + 4 * β' + 8 + α * 2 + β * 4 + min 2 4 - (2 * Fintype.card H + scaleSum glueScale (Sum.inr q)) = 2 * α' by
        omega, h2, e2]
    simp only [glueValue, withZero, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, one_pow, one_mul, mul_one]
    generalize nodeWeight (K := F) _ (some q) = w
    have h4 : 0 ^ α' * (Λ * (-Λ * (σ * P * s q ^ (T - 1) * w)) * (s q)⁻¹ ^ β) =
        -(0 ^ α' * Λ ^ 2 * σ * P * w * (s q ^ (T - 1) * (s q)⁻¹ ^ β)) := by ring
    rw [h4, e3]
    field_simp
    ring
  · have h3 := scaleSum_glue_inr (R := R) p
    rw [glueTerm, glueDiff_inr_inl, g1, g2, scaleSum_glue_inl_none, glueScale_none, glueScale_inr,
      show 4 * α' + 4 * β' + 8 + α * 4 + β * 2 + min 4 2 - (scaleSum glueScale (Sum.inr p) + 2 * Fintype.card H) = 2 * β' by
        omega, h2, e2]
    simp only [glueValue, withZero, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, one_pow, mul_one]
    generalize nodeWeight (K := F) _ (some p) = w
    have h4 : 0 ^ β' * (-Λ * (σ * P * s p ^ (T - 1) * w) * Λ * -1 * (s p)⁻¹ ^ α) =
        0 ^ β' * Λ ^ 2 * σ * P * w * (s p ^ (T - 1) * (s p)⁻¹ ^ α) := by ring
    rw [h4, e4]
    field_simp
    ring
  · have h3 := scaleSum_glue_inr (R := R) p
    have h3' := scaleSum_glue_inr (R := R) q
    rw [glueTerm, glueDiff_inr_inr, g2, g2, glueScale_inr, glueScale_inr,
      show 4 * α' + 4 * β' + 8 + α * 4 + β * 4 + min 4 4 -
        (scaleSum glueScale (Sum.inr p) + scaleSum glueScale (Sum.inr q)) = 0 by omega, pow_zero]
    simp only [glueValue, withZero, Sum.elim_inr, Option.elim_some, one_mul]
    generalize nodeWeight (K := F) _ (some p) = w
    generalize nodeWeight (K := F) _ (some q) = w'
    have h4 : -Λ * (σ * P * s p ^ (T - 1) * w) * (-Λ * (σ * P * s q ^ (T - 1) * w')) * ((s p)⁻¹ - (s q)⁻¹) *
        ((s p)⁻¹ ^ α * (s q)⁻¹ ^ β) = Λ ^ 2 * (σ * σ) * P ^ 2 * w * w' * ((s p)⁻¹ - (s q)⁻¹) *
          (s p ^ (T - 1) * (s p)⁻¹ ^ α) * (s q ^ (T - 1) * (s q)⁻¹ ^ β) := by ring
    have := hs0 p; have := hs0 q
    rw [h4, e3, e4, hsgn]
    field_simp
    ring

/-- The arcs from the vertices in `R` to the cluster. -/
theorem glueTerm_to_cluster {T c α β : ℕ} (hT : Fintype.card H = T) (hc : c + 4 * β + 2 = 4 * T) (hx0 : ∀ u, x u ≠ 0)
    (u : R) (p : H) : glueTerm x s c (T + α) β (Sum.inl (some u)) (Sum.inr p) = -nodeWeight (withZero x) none *
      (nodeWeight (withZero x) (some u) * x u * x u ^ α) * (nodeWeight (fun q => (s q)⁻¹) p * (s p)⁻¹ ^ β) := by
  have h3 := scaleSum_glue_inr (R := R) p
  have := hx0 u
  rw [glueTerm, glueDiff_inl_inr, glueWeight_inl, glueWeight_inr, scaleSum_glue_inl_some, glueScale_some, glueScale_inr, hT,
    show c + (T + α) * 0 + β * 4 + min 0 4 - (0 + scaleSum glueScale (Sum.inr p)) = 0 by omega, pow_zero]
  simp only [glueValue, Sum.elim_inl, Sum.elim_inr, Option.elim_some, pow_add]
  field_simp

/-- The arcs from the cluster to the vertices in `R`. -/
theorem glueTerm_from_cluster {T c α β : ℕ} (hT : Fintype.card H = T) (hc : c + 4 * α + 2 = 4 * T) (hx0 : ∀ u, x u ≠ 0)
    (u : R) (p : H) : glueTerm x s c α (T + β) (Sum.inr p) (Sum.inl (some u)) = nodeWeight (withZero x) none *
      (nodeWeight (withZero x) (some u) * x u * x u ^ β) * (nodeWeight (fun q => (s q)⁻¹) p * (s p)⁻¹ ^ α) := by
  have h3 := scaleSum_glue_inr (R := R) p
  have := hx0 u
  rw [glueTerm, glueDiff_inr_inl, glueWeight_inl, glueWeight_inr, scaleSum_glue_inl_some, glueScale_some, glueScale_inr, hT,
    show c + α * 4 + (T + β) * 0 + min 4 0 - (scaleSum glueScale (Sum.inr p) + 0) = 0 by omega, pow_zero]
  simp only [glueValue, Sum.elim_inl, Sum.elim_inr, Option.elim_some, pow_add]
  field_simp

theorem glueTerm_eq_zero {c α β : ℕ} {v w : Option R ⊕ H} (h : scaleSum (glueScale (R := R) (H := H)) v +
    scaleSum (glueScale (R := R) (H := H)) w < c + α * glueScale v + β * glueScale w + min (glueScale v) (glueScale w)) :
    glueTerm x s c α β v w = 0 := by
  rw [glueTerm, zero_pow (by omega), zero_mul]

/-- The entries that vanish. -/
theorem glue_entry_zero {T c α β : ℕ} (hT : Fintype.card H = T) (h0 : 0 < c) (h1 : 4 * T < c + 4 * β + 2)
    (h2 : 4 * T < c + 4 * α + 2) (h3 : 8 * T < c + 4 * α + 4 * β + 8) :
    constantCoeff (scaleEntry glueScale (glueValue x s) L c α β) = 0 := by
  rw [glue_entry]
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  by_cases h : v ≠ w ∧ L v w
  · rw [ite_eq_left h]
    refine glueTerm_eq_zero ?_
    rcases v with (_ | u) | p <;> rcases w with (_ | w) | q
    · exact absurd rfl h.1
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
    · have h9 := scaleSum_glue_inr (R := R) p
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · have h9 := scaleSum_glue_inr (R := R) p
      rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
    · have h8 := scaleSum_glue_inr (R := R) p
      have h9 := scaleSum_glue_inr (R := R) q
      rw [glueScale_inr, glueScale_inr]; omega
  · rw [ite_eq_right h]

/-- The block for the polynomials without the cluster. -/
theorem glue_entry_outer {T α β : ℕ} (hT : Fintype.card H = T) (hx0 : ∀ u, x u ≠ 0) :
    constantCoeff (scaleEntry glueScale (glueValue x s) L 0 (T + α) (T + β)) =
      ∑ u : Option R, ∑ w : Option R, if u ≠ w ∧ L (Sum.inl u) (Sum.inl w) then nodeWeight (withZero x) u *
        nodeWeight (withZero x) w * (withZero x u - withZero x w) * (withZero x u ^ α * withZero x w ^ β) else 0 := by
  have hz : ∀ v w : Option R ⊕ H, (∃ p, v = Sum.inr p) ∨ (∃ p, w = Sum.inr p) →
      glueTerm x s 0 (T + α) (T + β) v w = 0 := by
    intro v w h
    refine glueTerm_eq_zero ?_
    rcases h with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have h9 := scaleSum_glue_inr (R := R) p
      rcases w with (_ | w) | q
      · rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
      · rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
      · have h10 := scaleSum_glue_inr (R := R) q
        rw [glueScale_inr, glueScale_inr]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rcases v with (_ | w) | p
      · rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
      · rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
      · have h10 := scaleSum_glue_inr (R := R) p
        rw [glueScale_inr, glueScale_inr]; omega
  rw [glue_entry, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, hz _ _ (Or.inl ⟨_, rfl⟩), hz _ _ (Or.inr ⟨_, rfl⟩), ite_self, sum_const_zero, add_zero]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  by_cases h : u ≠ w ∧ L (Sum.inl u) (Sum.inl w)
  · rw [ite_eq_left h, ite_eq_left ⟨fun h' => h.1 (Sum.inl_injective h'), h.2⟩, glueTerm_outer hT h.1 hx0]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨fun e => h'.1 (congrArg _ e), h'.2⟩]

/-- The block for the polynomials of the cluster. -/
theorem glue_entry_inner {T α β α' β' : ℕ} (hT : Fintype.card H = T) (hα : α + α' + 2 = T) (hβ : β + β' + 2 = T)
    (hs0 : ∀ p, s p ≠ 0) :
    constantCoeff (scaleEntry glueScale (glueValue x s) L (4 * α' + 4 * β' + 8) α β) =
      -(nodeWeight (withZero x) none * ∏ q, s q) ^ 2 * ∑ a : Option H, ∑ b : Option H,
        if a ≠ b ∧ L (innerName a) (innerName b) then nodeWeight (withZero s) a * nodeWeight (withZero s) b *
          (withZero s a - withZero s b) * (withZero s a ^ α' * withZero s b ^ β') else 0 := by
  have hz : ∀ v w : Option R ⊕ H, (∃ u, v = Sum.inl (some u)) ∨ (∃ u, w = Sum.inl (some u)) →
      glueTerm x s (4 * α' + 4 * β' + 8) α β v w = 0 := by
    intro v w h
    refine glueTerm_eq_zero ?_
    rcases h with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rcases w with (_ | w) | q
      · rw [scaleSum_glue_inl_none, scaleSum_glue_inl_some, glueScale_none, glueScale_some]; omega
      · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some, glueScale_some]; omega
      · have h10 := scaleSum_glue_inr (R := R) q
        rw [scaleSum_glue_inl_some, glueScale_inr, glueScale_some]; omega
    · rcases v with (_ | w) | p
      · rw [scaleSum_glue_inl_none, scaleSum_glue_inl_some, glueScale_none, glueScale_some]; omega
      · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some, glueScale_some]; omega
      · have h10 := scaleSum_glue_inr (R := R) p
        rw [scaleSum_glue_inl_some, glueScale_inr, glueScale_some]; omega
  have hsum : ∀ f : Option R ⊕ H → F, (∀ u, f (Sum.inl (some u)) = 0) → ∑ v, f v = ∑ a : Option H, f (innerName a) := by
    intro f hf
    rw [Fintype.sum_sum_type, Fintype.sum_option, sum_eq_zero fun u _ => hf u, add_zero, Fintype.sum_option]
    rfl
  rw [glue_entry, hsum _ fun u => sum_eq_zero fun w _ => by rw [hz _ _ (Or.inl ⟨u, rfl⟩), ite_self], mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hsum _ fun u => by rw [hz _ _ (Or.inr ⟨u, rfl⟩), ite_self], mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hinj : a ≠ b → (innerName a : Option R ⊕ H) ≠ innerName b := by
    intro h; rcases a with _ | a <;> rcases b with _ | b <;> simp [innerName] at h ⊢
    exact h
  by_cases h : a ≠ b ∧ L (innerName a) (innerName b)
  · rw [ite_eq_left h, ite_eq_left ⟨hinj h.1, h.2⟩, glueTerm_inner hT hα hβ h.1 hs0]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨fun e => h'.1 (congrArg _ e), h'.2⟩, mul_zero]

/-- The block for the arcs from `R` to the cluster. It can be written with the arcs from the cluster to `R`. -/
theorem glue_entry_to {T c α β : ℕ} (hL : IsTournament L) (hT : Fintype.card H = T) (hc : c + 4 * β + 2 = 4 * T)
    (hβ : β + 2 ≤ T) (hx0 : ∀ u, x u ≠ 0) (hs : Function.Injective s) :
    constantCoeff (scaleEntry glueScale (glueValue x s) L c (T + α) β) = nodeWeight (withZero x) none *
      ∑ p, ∑ u : Option R, if L (Sum.inr p) (Sum.inl u) then nodeWeight (fun q => (s q)⁻¹) p * nodeWeight (withZero x) u *
        withZero x u * ((s p)⁻¹ ^ β * withZero x u ^ α) else 0 := by
  have hy : Function.Injective fun q => (s q)⁻¹ := fun p q h => hs (inv_injective h)
  have hz : ∀ v w : Option R ⊕ H, (v = Sum.inl none ∨ ∃ p, v = Sum.inr p) ∨ (∃ u, w = Sum.inl u) → v ≠ w →
      glueTerm x s c (T + α) β v w = 0 := by
    intro v w h hvw
    refine glueTerm_eq_zero ?_
    rcases v with (_ | u) | p <;> rcases w with (_ | w) | q
    · exact absurd rfl hvw
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some]; omega
    · simp at h
    · have h9 := scaleSum_glue_inr (R := R) p
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · have h9 := scaleSum_glue_inr (R := R) p
      rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
    · have h8 := scaleSum_glue_inr (R := R) p
      have h9 := scaleSum_glue_inr (R := R) q
      rw [glueScale_inr, glueScale_inr]; omega
  have hz' : ∀ v w : Option R ⊕ H, (v = Sum.inl none ∨ ∃ p, v = Sum.inr p) ∨ (∃ u, w = Sum.inl u) →
      (if v ≠ w ∧ L v w then glueTerm x s c (T + α) β v w else 0) = 0 := by
    intro v w h
    by_cases h1 : v ≠ w ∧ L v w
    · rw [ite_eq_left h1, hz v w h h1.1]
    · rw [ite_eq_right h1]
  rw [glue_entry, Fintype.sum_sum_type, Fintype.sum_option, sum_eq_zero fun w _ => hz' _ w (Or.inl (Or.inl rfl)), zero_add,
    sum_eq_zero fun p _ => sum_eq_zero fun w _ => hz' _ w (Or.inl (Or.inr ⟨p, rfl⟩)), add_zero, sum_comm (s := univ (α := H)),
    mul_sum, Fintype.sum_option]
  have h1 : (nodeWeight (withZero x) none * ∑ p, if L (Sum.inr p) (Sum.inl none) then nodeWeight (fun q => (s q)⁻¹) p *
      nodeWeight (withZero x) none * withZero x none * ((s p)⁻¹ ^ β * withZero x none ^ α) else 0) = 0 := by
    rw [sum_eq_zero, mul_zero]
    intro p _
    simp [withZero]
  rw [h1, zero_add]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun w _ => hz' _ _ (Or.inr ⟨w, rfl⟩), zero_add]
  have h2 : ∑ p, nodeWeight (fun q => (s q)⁻¹) p * (s p)⁻¹ ^ β = 0 := sum_nodeWeight_pow hy (by omega)
  have h3 : ∀ p, (if (Sum.inl (some u) : Option R ⊕ H) ≠ Sum.inr p ∧ L (Sum.inl (some u)) (Sum.inr p) then
      glueTerm x s c (T + α) β (Sum.inl (some u)) (Sum.inr p) else 0) =
      nodeWeight (withZero x) none * (if L (Sum.inr p) (Sum.inl (some u)) then nodeWeight (fun q => (s q)⁻¹) p *
        nodeWeight (withZero x) (some u) * withZero x (some u) * ((s p)⁻¹ ^ β * withZero x (some u) ^ α) else 0) -
      nodeWeight (withZero x) none * (nodeWeight (withZero x) (some u) * x u * x u ^ α) *
        (nodeWeight (fun q => (s q)⁻¹) p * (s p)⁻¹ ^ β) := by
    intro p
    have h4 : (Sum.inl (some u) : Option R ⊕ H) ≠ Sum.inr p := Sum.inl_ne_inr
    by_cases h : L (Sum.inl (some u)) (Sum.inr p)
    · rw [ite_eq_left ⟨h4, h⟩, ite_eq_right ((hL _ _ h4).mp h), glueTerm_to_cluster hT hc hx0]; ring
    · rw [ite_eq_right fun h' => h h'.2, ite_eq_left (by_contra fun h' => h ((hL _ _ h4).mpr h'))]
      simp only [withZero, Option.elim_some]; ring
  rw [sum_congr rfl fun p _ => h3 p, sum_sub_distrib, ← mul_sum, ← mul_sum, h2, mul_zero, sub_zero]

/-- The block for the arcs from the cluster to `R`. -/
theorem glue_entry_from {T c α β : ℕ} (hT : Fintype.card H = T) (hc : c + 4 * α + 2 = 4 * T)
    (hα : α + 2 ≤ T) (hx0 : ∀ u, x u ≠ 0) :
    constantCoeff (scaleEntry glueScale (glueValue x s) L c α (T + β)) = nodeWeight (withZero x) none *
      ∑ p, ∑ u : Option R, if L (Sum.inr p) (Sum.inl u) then nodeWeight (fun q => (s q)⁻¹) p * nodeWeight (withZero x) u *
        withZero x u * ((s p)⁻¹ ^ α * withZero x u ^ β) else 0 := by
  have hz : ∀ v w : Option R ⊕ H, (w = Sum.inl none ∨ ∃ p, w = Sum.inr p) ∨ (∃ u, v = Sum.inl u) → v ≠ w →
      glueTerm x s c α (T + β) v w = 0 := by
    intro v w h hvw
    refine glueTerm_eq_zero ?_
    rcases v with (_ | u) | p <;> rcases w with (_ | w) | q
    · exact absurd rfl hvw
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_none, glueScale_some, glueScale_none]; omega
    · rw [scaleSum_glue_inl_some, scaleSum_glue_inl_some]; omega
    · have h9 := scaleSum_glue_inr (R := R) q
      rw [scaleSum_glue_inl_some, glueScale_some, glueScale_inr]; omega
    · have h9 := scaleSum_glue_inr (R := R) p
      rw [scaleSum_glue_inl_none, glueScale_none, glueScale_inr]; omega
    · simp at h
    · have h8 := scaleSum_glue_inr (R := R) p
      have h9 := scaleSum_glue_inr (R := R) q
      rw [glueScale_inr, glueScale_inr]; omega
  have hz' : ∀ v w : Option R ⊕ H, (w = Sum.inl none ∨ ∃ p, w = Sum.inr p) ∨ (∃ u, v = Sum.inl u) →
      (if v ≠ w ∧ L v w then glueTerm x s c α (T + β) v w else 0) = 0 := by
    intro v w h
    by_cases h1 : v ≠ w ∧ L v w
    · rw [ite_eq_left h1, hz v w h h1.1]
    · rw [ite_eq_right h1]
  rw [glue_entry, Fintype.sum_sum_type, sum_eq_zero fun u _ => sum_eq_zero fun w _ => hz' _ w (Or.inr ⟨u, rfl⟩), zero_add,
    mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun q _ => hz' (Sum.inr p) (Sum.inr q) (Or.inl (Or.inr ⟨q, rfl⟩)), add_zero,
    Fintype.sum_option, Fintype.sum_option, hz' _ _ (Or.inl (Or.inl rfl))]
  have h1 : (if L (Sum.inr p) (Sum.inl none) then nodeWeight (fun q => (s q)⁻¹) p * nodeWeight (withZero x) none *
      withZero x none * ((s p)⁻¹ ^ α * withZero x none ^ β) else 0) = 0 := by simp [withZero]
  rw [h1, zero_add, zero_add, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : L (Sum.inr p) (Sum.inl (some u))
  · rw [ite_eq_left ⟨Sum.inr_ne_inl, h⟩, ite_eq_left h, glueTerm_from_cluster hT hc hx0]
    simp only [withZero, Option.elim_some]; ring
  · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h, mul_zero]

/-- The matrix of the limit. -/
theorem glue_limit (hL : IsTournament L) {i k j m : ℕ} (hH : Fintype.card H = i + j) (hx0 : ∀ u, x u ≠ 0)
    (hs : Function.Injective s) (hs0 : ∀ p, s p ≠ 0) :
    (Matrix.of fun a b : GlueIndex i k j m => constantCoeff (scaleEntry glueScale (glueValue x s) L (gshift a + gshift b)
      (gdeg1 b + gdeg2 a) (gdeg2 b + gdeg1 a))) =
      fromBlocks (fromBlocks (wMatrix (nodeWeight (withZero x)) (withZero x) (fun u w => L (Sum.inl u) (Sum.inl w)) m k) 0 0
        (fromBlocks 0 (nodeWeight (withZero x) none • crossMatrix (withZero x) (fun p => (s p)⁻¹)
          (fun p u => L (Sum.inr p) (Sum.inl u)) i k j m) (nodeWeight (withZero x) none •
            (crossMatrix (withZero x) (fun p => (s p)⁻¹) (fun p u => L (Sum.inr p) (Sum.inl u)) i k j m)ᵀ) 0)) 0 0
        (-(nodeWeight (withZero x) none * ∏ q, s q) ^ 2 • (wMatrix (nodeWeight (withZero s)) (withZero s)
          (fun a b => L (innerName a) (innerName b)) i j).submatrix (fun e => (Fin.rev e.1, Fin.rev e.2))
            fun e => (Fin.rev e.1, Fin.rev e.2)) := by
  ext a b
  rw [Matrix.of_apply]
  rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b <;>
    simp only [gdeg1, gdeg2, gshift, deg1, deg2, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.submatrix_apply] <;>
    have h1 := a.1.isLt <;> have h2 := a.2.isLt <;> have h3 := b.1.isLt <;> have h4 := b.2.isLt
  · rw [show i + (b.1 : ℕ) + (j + a.2) = i + j + (b.1 + a.2) by omega, show j + (b.2 : ℕ) + (i + a.1) = i + j + (b.2 + a.1) by
      omega, glue_entry_outer hH hx0, wMatrix]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [pow_add, pow_add]; ring
    · rfl
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [show i + (b.2 : ℕ) + (j + a.2) = i + j + (a.2 + b.2) by omega, glue_entry_to hL hH (by omega) (by omega) hx0 hs,
      crossMatrix, add_comm (b.1 : ℕ)]
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [show j + (b.2 : ℕ) + (i + a.2) = i + j + (b.2 + a.2) by omega, glue_entry_from hH (by omega) (by omega) hx0, crossMatrix]
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · exact glue_entry_zero hH (by omega) (by omega) (by omega) (by omega)
  · rw [show 4 * (i - (a.1 : ℕ)) + 4 * (j - a.2) - 4 + (4 * (i - (b.1 : ℕ)) + 4 * (j - b.2) - 4) =
      4 * ((Fin.rev b.1 : ℕ) + Fin.rev a.2) + 4 * ((Fin.rev b.2 : ℕ) + Fin.rev a.1) + 8 by
        simp only [Fin.val_rev]; omega,
      glue_entry_inner hH (α' := (Fin.rev b.1 : ℕ) + Fin.rev a.2) (β' := (Fin.rev b.2 : ℕ) + Fin.rev a.1)
        (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega) hs0, wMatrix]
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [pow_add, pow_add]; ring
    · rfl

/-- **One cluster and one vertex between the cluster and the other vertices.** The vertices outside the cluster `H` are `R` and
the vertex `none`. The radical of the local form for the degrees less than `m + i` and less than `k + j` is at most as large as
the sum of the radical without the cluster for the degrees less than `m` and `k`, the radical of the cluster together with
the vertex `none` for the degrees less than `i` and `j`, and the defect of the pairing between the cluster and `R`. -/
theorem finrank_radical_glue [Algebra (ZMod 2) F] (hL : IsTournament L) (hx : Function.Injective (withZero x))
    (hs : Function.Injective (withZero s)) {i k j m : ℕ} (hH : Fintype.card H = i + j) :
    finrank (RatFun (Option R ⊕ H)) (radical (var : Option R ⊕ H → RatFun (Option R ⊕ H)) L (m + i) (k + j)) +
      2 * (crossMatrix (withZero x) (fun p => (s p)⁻¹) (fun p u => L (Sum.inr p) (Sum.inl u)) i k j m).rank ≤
      finrank F (radical (withZero x) (fun u w => L (Sum.inl u) (Sum.inl w)) m k) +
        finrank F (radical (withZero s) (fun a b => L (innerName a) (innerName b)) i j) + i * k + j * m := by
  have hx0 : ∀ u, x u ≠ 0 := fun u hu => by
    have := hx (a₁ := some u) (a₂ := none) hu
    simp at this
  have hs0 : ∀ u, s u ≠ 0 := fun u hu => by
    have := hs (a₁ := some u) (a₂ := none) hu
    simp at this
  have hs1 : Function.Injective s := fun p q h => Option.some_injective _ (hs (a₁ := some p) (a₂ := some q) h)
  have h1 := finrank_radical_scales (lam := glueScale) (z := glueValue x s) (L := L)
    (fun a : GlueIndex i k j m => (⟨gdeg1 a, gdeg1_lt a⟩ : Fin (m + i))) (fun a => (⟨gdeg2 a, gdeg2_lt a⟩ : Fin (k + j))) gshift
    (fun v w h => by rw [constantCoeff_scaleDiff]; exact glueDiff_ne hx hs h)
    (fun a b v w h => glue_order hH (glueOK_index rfl a b) v w h)
  have h2 := glue_limit (x := x) (s := s) hL (i := i) (k := k) (j := j) (m := m) hH hx0 hs1 hs0
  change finrank _ _ + (Matrix.of fun a b : GlueIndex i k j m => constantCoeff (scaleEntry glueScale (glueValue x s) L
    (gshift a + gshift b) (gdeg1 b + gdeg2 a) (gdeg2 b + gdeg1 a))).rank ≤ _ at h1
  rw [h2] at h1
  have h3 : nodeWeight (withZero x) none ≠ 0 := nodeWeight_ne_zero hx none
  have h4 : -(nodeWeight (withZero x) none * ∏ q, s q) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero h3 (prod_ne_zero_iff.mpr fun q _ => hs0 q)))
  have h5 := rank_blocks_le (wMatrix (nodeWeight (withZero x)) (withZero x) (fun u w => L (Sum.inl u) (Sum.inl w)) m k)
    (crossMatrix (withZero x) (fun p => (s p)⁻¹) (fun p u => L (Sum.inr p) (Sum.inl u)) i k j m) h3
  obtain ⟨A, hA⟩ : ∃ A, A = wMatrix (nodeWeight (withZero x)) (withZero x) (fun u w => L (Sum.inl u) (Sum.inl w)) m k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = wMatrix (nodeWeight (withZero s)) (withZero s) (fun a b => L (innerName a) (innerName b)) i j :=
    ⟨_, rfl⟩
  have h6 := finrank_radical_add_rank (L := fun u w => L (Sum.inl u) (Sum.inl w)) (m := m) (n := k) (withZero x)
  have h7 := finrank_radical_add_rank (L := fun a b => L (innerName a) (innerName b)) (m := i) (n := j) (withZero s)
  rw [← hA] at h1 h5 h6
  rw [← hB] at h1 h7
  let e : Fin i × Fin j ≃ Fin i × Fin j := Equiv.prodCongr Fin.revPerm Fin.revPerm
  have h8 : (-(nodeWeight (withZero x) none * ∏ q, s q) ^ 2 • B.submatrix
      (fun a : Fin i × Fin j => (Fin.rev a.1, Fin.rev a.2)) fun a : Fin i × Fin j => (Fin.rev a.1, Fin.rev a.2)).rank =
        B.rank := by
    rw [rank_smul_ne h4]
    exact Matrix.rank_submatrix B e e
  have h9 := le_trans (add_le_add h5 (le_of_eq h8.symm)) (rank_add_blocks _ _)
  have h10 : (m + i) * (k + j) = m * k + i * k + j * m + i * j := by ring
  omega

end Limit

end Glue

end OddCrossing
