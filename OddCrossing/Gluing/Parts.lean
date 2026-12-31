import OddCrossing.Gluing.Disjoint

/-! **The gluing theorems for independent variables.** The vertices of a tournament are divided into two parts `H` and `R`. The rank of the
pairing between the two parts is a number that only depends on the arcs from `H` to `R`. The radical of the local form is at most as large as
the two radicals for the parts and the defect of the pairing. There are two versions: the parts share one vertex, or they are disjoint. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Points

variable {K₁ : Type} [Field K₁]

/-- The rational functions in independent variables for the points. -/
abbrev PointField (K₁ V : Type) [Field K₁] : Type := FractionRing (MvPolynomial V K₁)

/-- The variables. -/
def pointVar (K₁ : Type) {V : Type} [Field K₁] (u : V) : PointField K₁ V :=
  algebraMap (MvPolynomial V K₁) (PointField K₁ V) (MvPolynomial.X u)

end Points

section Pairing

variable {R H F : Type} [Fintype R] [Fintype H] [Field F]

/-- The pairing for the inverse numbers of the cluster. -/
theorem rank_crossMatrix_inv (x : R → F) {s : H → F} (hs0 : ∀ p, s p ≠ 0) (E : H → R → Prop) {i k j m : ℕ}
    (hH : Fintype.card H = i + j) :
    (crossMatrix x s E i k j m).rank ≤ (crossMatrix x (fun p => (s p)⁻¹) E i k j m).rank := by
  obtain ⟨c, hc⟩ : ∃ c : F, c = (-1) ^ (i + j - 1) * ∏ q, s q := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (prod_ne_zero_iff.mpr fun q _ => hs0 q)
  have h1 : crossMatrix x s E i k j m = c⁻¹ • (crossMatrix x (fun p => (s p)⁻¹) E i k j m).submatrix
      (fun a => (Fin.rev a.1, a.2)) fun a => (Fin.rev a.1, a.2) := by
    ext a b
    rw [Matrix.smul_apply, Matrix.submatrix_apply, crossMatrix, crossMatrix, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : E p u
    · rw [ite_eq_left h, ite_eq_left h, nodeWeight_inv hs0, hH, ← hc, ← nodeWeight_withZero_some hs0 p]
      have h2 := a.1.isLt
      have h3 := b.1.isLt
      have := hs0 p
      simp only [Fin.val_rev, withZero, Option.elim_some]
      rw [show i + j - 1 = (i - (a.1 + 1) + (j - (b.1 + 1))) + (a.1 + b.1) + 1 by omega, pow_add _ _ 1, pow_add, inv_pow]
      field_simp
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [h1, rank_smul_ne (inv_ne_zero hc0)]
  exact Matrix.rank_submatrix_le _ _ _

/-- The arcs to the vertex with the number zero do not matter. -/
theorem crossMatrix_congr (x : R → F) (y : H → F) {E E' : H → Option R → Prop} (h : ∀ p u, E p (some u) ↔ E' p (some u))
    (i k j m : ℕ) : crossMatrix (withZero x) y E i k j m = crossMatrix (withZero x) y E' i k j m := by
  ext a b
  rw [crossMatrix, crossMatrix]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_option, Fintype.sum_option]
  congr 1
  · simp [withZero]
  · exact sum_congr rfl fun u _ => by simp only [h p u]

/-- The field with the numbers of the cluster. -/
abbrev InnerField (H : Type) : Type := PointField (ZMod 2) H

/-- The field with all numbers. -/
abbrev PairField (R H : Type) : Type := PointField (InnerField H) R

/-- The numbers of the cluster in the field with all numbers. -/
def innerNumber (R : Type) {H : Type} (p : H) : PairField R H := algebraMap (InnerField H) (PairField R H) (pointVar (ZMod 2) p)

/-- The rank of the pairing between two sets of vertices, for independent numbers. -/
def pairRank {R H : Type} [Fintype R] [Fintype H] (E : H → R → Prop) (i k j m : ℕ) : ℕ :=
  (crossMatrix (withZero (pointVar (InnerField H) : R → PairField R H)) (innerNumber R)
    (fun p u => u.elim False (E p)) i k j m).rank

variable {V : Type} [Fintype V]

/-- The numbers of the first part. -/
theorem numbers_outer (R H : Type) : ∃ g : MvPolynomial R (ZMod 2) →+* PairField R H, Function.Injective g ∧
    ∀ u, g (MvPolynomial.X u) = pointVar (InnerField H) u := by
  refine ⟨(algebraMap (MvPolynomial R (InnerField H)) (PairField R H)).comp
    (MvPolynomial.map (algebraMap (ZMod 2) (InnerField H))), ?_, fun u => ?_⟩
  · exact (IsFractionRing.injective (MvPolynomial R (InnerField H)) (PairField R H)).comp
      (MvPolynomial.map_injective _ (algebraMap (ZMod 2) (InnerField H)).injective)
  · change algebraMap (MvPolynomial R (InnerField H)) (PairField R H)
      (MvPolynomial.map (algebraMap (ZMod 2) (InnerField H)) (MvPolynomial.X u)) = _
    rw [MvPolynomial.map_X]; rfl

/-- The numbers of the second part. -/
theorem numbers_inner (R H : Type) : ∃ g : MvPolynomial H (ZMod 2) →+* PairField R H, Function.Injective g ∧
    ∀ p, g (MvPolynomial.X p) = innerNumber R p :=
  ⟨(algebraMap (InnerField H) (PairField R H)).comp (algebraMap (MvPolynomial H (ZMod 2)) (InnerField H)),
    (algebraMap (InnerField H) (PairField R H)).injective.comp
      (IsFractionRing.injective (MvPolynomial H (ZMod 2)) (InnerField H)), fun _ => rfl⟩

theorem injective_of_numbers {A K : Type} [Fintype A] [Field K] {g : MvPolynomial A (ZMod 2) →+* K} (hg : Function.Injective g)
    {x : A → K} (hx : ∀ u, g (MvPolynomial.X u) = x u) : Function.Injective x ∧ ∀ u, x u ≠ 0 := by
  constructor
  · intro u w h
    rw [← hx, ← hx] at h
    exact MvPolynomial.X_injective (hg h)
  · intro u h
    rw [← hx] at h
    exact MvPolynomial.X_ne_zero u (hg (h.trans (map_zero g).symm))

/-- **Two parts with one common vertex.** -/
theorem radical_glue_pair {L : V → V → Prop} (hL : IsTournament L) {i k j m : ℕ} (hH : Fintype.card H = i + j)
    (e : Option R ⊕ H ≃ V) :
    finrank (RatFun V) (radical (var : V → RatFun V) L (m + i) (k + j)) +
      2 * pairRank (fun p u => L (e (Sum.inr p)) (e (Sum.inl (some u)))) i k j m ≤
      finrank (RatFun (Option R)) (radical (var : Option R → RatFun (Option R))
        (fun u w => L (e (Sum.inl u)) (e (Sum.inl w))) m k) +
      finrank (RatFun (Option H)) (radical (var : Option H → RatFun (Option H))
        (fun a b => L (e (innerName a)) (e (innerName b))) i j) + i * k + j * m := by
  let _ : Algebra (ZMod 2) (PairField R H) :=
    ((algebraMap (InnerField H) (PairField R H)).comp (algebraMap (ZMod 2) (InnerField H))).toAlgebra
  obtain ⟨g₁, hg₁, hx₁⟩ := numbers_outer R H
  obtain ⟨g₂, hg₂, hx₂⟩ := numbers_inner R H
  obtain ⟨i1, z1⟩ := injective_of_numbers hg₁ hx₁
  obtain ⟨i2, z2⟩ := injective_of_numbers hg₂ hx₂
  have h1 := finrank_radical_equiv e L (m + i) (k + j)
  have h2 := finrank_radical_glue (F := PairField R H) (x := pointVar (InnerField H)) (s := innerNumber R) (hL.comap e.injective) (withZero_injective i1 z1)
    (withZero_injective i2 z2) (i := i) (k := k) (j := j) (m := m) hH
  have h3 := finrank_radical_withZero (L := fun u w => L (e (Sum.inl u)) (e (Sum.inl w))) (m := m) (n := k) hg₁ hx₁
  have h4 := finrank_radical_withZero (L := fun a b => L (e (innerName a)) (e (innerName b))) (m := i) (n := j) hg₂ hx₂
  have h5 : pairRank (fun p u => L (e (Sum.inr p)) (e (Sum.inl (some u)))) i k j m ≤ (crossMatrix
      (withZero (pointVar (InnerField H) : R → PairField R H)) (fun p => (innerNumber R p)⁻¹)
        (fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) i k j m).rank := by
    refine le_trans (le_of_eq ?_) (rank_crossMatrix_inv (withZero (pointVar (InnerField H) : R → PairField R H)) z2
      (fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) hH)
    rw [pairRank]
    refine congrArg Matrix.rank (crossMatrix_congr _ _ (E' := fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) (fun p u => ?_) i k j m)
    exact Iff.rfl
  omega

/-- **Two disjoint parts.** -/
theorem radical_minus_pair {L : V → V → Prop} (hL : IsTournament L) {i k j m : ℕ} (hH : Fintype.card H = i + j) (hj : 1 ≤ j)
    (e : R ⊕ H ≃ V) :
    finrank (RatFun V) (radical (var : V → RatFun V) L (m + i) (k + j)) +
      2 * pairRank (fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) i (k + 1) j m ≤
      finrank (RatFun R) (radical (var : R → RatFun R) (fun u w => L (e (Sum.inl u)) (e (Sum.inl w))) m k) +
      finrank (RatFun H) (radical (var : H → RatFun H) (fun p q => L (e (Sum.inr p)) (e (Sum.inr q))) i (j - 1)) +
        i * (k + 1) + j * m := by
  let _ : Algebra (ZMod 2) (PairField R H) :=
    ((algebraMap (InnerField H) (PairField R H)).comp (algebraMap (ZMod 2) (InnerField H))).toAlgebra
  obtain ⟨g₁, hg₁, hx₁⟩ := numbers_outer R H
  obtain ⟨g₂, hg₂, hx₂⟩ := numbers_inner R H
  obtain ⟨i1, z1⟩ := injective_of_numbers hg₁ hx₁
  obtain ⟨i2, z2⟩ := injective_of_numbers hg₂ hx₂
  have h1 := finrank_radical_equiv e L (m + i) (k + j)
  have h2 := finrank_radical_minus (F := PairField R H) (x := pointVar (InnerField H)) (y := innerNumber R) (hL.comap e.injective) i1 z1 i2
    (i := i) (k := k) (j := j) (m := m) hH hj
  have h3 := finrank_radical_generic (L := fun u w => L (e (Sum.inl u)) (e (Sum.inl w))) (m := m) (n := k) hg₁ hx₁
  have h4 := finrank_radical_generic (L := fun p q => L (e (Sum.inr p)) (e (Sum.inr q))) (m := i) (n := j - 1) hg₂ hx₂
  have h5 : pairRank (fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) i (k + 1) j m = (crossMatrix
      (withZero (pointVar (InnerField H) : R → PairField R H)) (innerNumber R) (crossRel fun a b => L (e a) (e b))
        i (k + 1) j m).rank := by
    rw [pairRank]
    refine congrArg Matrix.rank (crossMatrix_congr _ _ (E' := crossRel fun a b => L (e a) (e b)) (fun p u => ?_) i (k + 1) j m)
    exact Iff.rfl
  omega

end Pairing

end OddCrossing
