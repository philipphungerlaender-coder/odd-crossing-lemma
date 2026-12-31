import OddCrossing.Gluing.Halving
import OddCrossing.Pairing.Determinant

/-! **The pairing between two sets of vertices as a system of linear equations without denominators.** So the numbers of the vertices may be
the same at a special point. If the system has only the zero solution at any point, then the pairing has full rank. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Kernel

variable {R H V : Type} [Fintype R] [Fintype H] [Fintype V]

/-- The linear equations for the kernel of the pairing, with any weights. -/
def sysMatrix {A : Type} [CommRing A] (w : H → A) (x : R → A) (y : H → A) (E : H → R → Prop) (i j m : ℕ) :
    Matrix (R × Fin i) ((Fin i × Fin (m + 1)) ⊕ (Fin j × Fin m)) A :=
  fun r => Sum.elim (fun c => if c.1 = r.2 then x r.1 ^ (c.2 : ℕ) else 0) fun c =>
    x r.1 ^ ((c.2 : ℕ) + 1) * ∑ p, if E p r.1 then w p * y p ^ ((r.2 : ℕ) + c.1) else 0

section Cross

variable {K : Type} [Field K]

/-- The kernel of the pairing is not larger than the space of solutions of the linear equations. -/
theorem finrank_ker_cross_le {x : R → K} (hx : Function.Injective x) (y : H → K) (E : H → R → Prop) {i k j m : ℕ}
    (hk : 1 ≤ k) (hR : Fintype.card R = m + k + 1) :
    finrank K (LinearMap.ker (crossMatrix x y E i k j m).mulVecLin) ≤
      finrank K (LinearMap.ker (sysMatrix (nodeWeight y) x y E i j m).mulVecLin) := by
  let π : ((Fin i × Fin (m + 1)) ⊕ (Fin j × Fin m) → K) →ₗ[K] (Fin j × Fin m → K) :=
    { toFun := fun v => v ∘ Sum.inr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine le_trans (Submodule.finrank_mono (?_ : _ ≤ (LinearMap.ker (sysMatrix (nodeWeight y) x y E i j m).mulVecLin).map π))
    (Submodule.finrank_map_le _ _)
  intro g hg
  have hg0 : crossMatrix x y E i k j m *ᵥ g = 0 := hg
  -- the values of the second part of the equations
  let V : Fin i → R → K := fun κ u => ∑ c : Fin j × Fin m,
    x u ^ ((c.2 : ℕ) + 1) * (∑ p, if E p u then nodeWeight y p * y p ^ ((κ : ℕ) + c.1) else 0) * g c
  have h1 : ∀ κ : Fin i, ∀ e ≤ k - 1, ∑ u, x u ^ e * (nodeWeight x u * V κ u) = 0 := by
    intro κ e he
    have h2 := congrFun hg0 (κ, ⟨e, by omega⟩)
    rw [Pi.zero_apply] at h2
    rw [← h2, Matrix.mulVec, dotProduct]
    simp only [V, crossMatrix, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
    split_ifs
    · simp only [pow_add, pow_one]; ring
    · simp
  have h3 : ∀ κ : Fin i, ∃ P : Polynomial K, Low (m + 1) P ∧ ∀ u, V κ u = P.eval (x u) := by
    intro κ
    obtain ⟨P, hP, h4⟩ := exists_weighted hx (q := k - 1) (by omega) (h1 κ)
    refine ⟨P, by rwa [show Fintype.card R - (k - 1) - 1 = m + 1 by omega] at hP, fun u => ?_⟩
    exact mul_left_cancel₀ (nodeWeight_ne_zero hx u) (h4 u)
  choose P hP1 hP2 using h3
  refine ⟨Sum.elim (fun c => -(P c.1).coeff c.2) g, ?_, rfl⟩
  change sysMatrix (nodeWeight y) x y E i j m *ᵥ _ = 0
  funext r
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [sysMatrix, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  have h5 : ∑ c : Fin j × Fin m, x r.1 ^ ((c.2 : ℕ) + 1) *
      (∑ p, if E p r.1 then nodeWeight y p * y p ^ ((r.2 : ℕ) + c.1) else 0) * g c = (P r.2).eval (x r.1) := hP2 r.2 r.1
  rw [h5, (hP1 r.2).eval_eq, Fintype.sum_prod_type, sum_eq_single r.2]
  · rw [← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [ite_eq_left rfl]; ring
  · intro κ _ hκ
    exact sum_eq_zero fun a _ => by rw [ite_eq_right hκ, zero_mul]
  · intro h; exact absurd (mem_univ _) h

end Cross

/-- Linear equations for polynomials of degree less than `m`: at the point `x u` the values of the polynomials satisfy the
equations with the matrix `N u`. -/
def evalMatrix {V I C A : Type} [CommRing A] (x : V → A) (N : V → Matrix I C A) (m : ℕ) : Matrix (V × I) (C × Fin m) A :=
  fun r c => x r.1 ^ (c.2 : ℕ) * N r.1 r.2 c.1

/-- The rank for independent points. -/
def evalRank {V I C K₁ : Type} [Fintype V] [Fintype I] [Fintype C] [Field K₁] (N : V → Matrix I C K₁) (m : ℕ) : ℕ :=
  (evalMatrix (pointVar K₁) (fun u => (N u).map (algebraMap K₁ (PointField K₁ V))) m).rank

variable {K₁ : Type} [Field K₁]

/-- The equations at one vertex, for the numbers `y` of the cluster. -/
def vertexMatrix {H V K₁ : Type} [Fintype H] [Field K₁] (y : H → K₁) (E : H → V → Prop) (i j : ℕ) (u : V) :
    Matrix (Fin i) (Fin i ⊕ Fin j) K₁ := fun κ =>
  Sum.elim (fun c => if c = κ then 1 else 0) fun c => ∑ p, if E p u then nodeWeight y p * y p ^ ((κ : ℕ) + c) else 0

/-- The linear equations with the value zero at one vertex. -/
theorem finrank_ker_sys_le_eval (y : H → K₁) (E : H → R → Prop) (i j m : ℕ) (e : Option V ≃ R) :
    finrank (PointField K₁ V) (LinearMap.ker (sysMatrix (nodeWeight fun p => algebraMap K₁ (PointField K₁ V) (y p))
      (fun u => (e.symm u).elim 0 (pointVar K₁)) (fun p => algebraMap K₁ (PointField K₁ V) (y p)) E i j m).mulVecLin) +
      evalRank (vertexMatrix y (fun p v => E p (e (some v))) i j) m ≤ (i + j) * m := by
  set K := PointField K₁ V with hK
  set yK : H → K := fun p => algebraMap K₁ K (y p) with hyK
  set M := sysMatrix (nodeWeight yK) (fun u => (e.symm u).elim 0 (pointVar K₁)) yK E i j m with hM
  set N := evalMatrix (pointVar K₁) (fun v => (vertexMatrix y (fun p v => E p (e (some v))) i j v).map (algebraMap K₁ K)) m
    with hN
  have hx : ∀ v : V, pointVar K₁ v ≠ (0 : K) := fun v h => MvPolynomial.X_ne_zero v (R := K₁)
    (IsFractionRing.injective (MvPolynomial V K₁) (PointField K₁ V) (h.trans (map_zero _).symm))
  -- the rows of the equations
  have hrow : ∀ (v : (Fin i × Fin (m + 1)) ⊕ (Fin j × Fin m) → K) (u : R) (κ : Fin i), (M *ᵥ v) (u, κ) =
      ∑ a : Fin (m + 1), ((e.symm u).elim 0 (pointVar K₁)) ^ (a : ℕ) * v (Sum.inl (κ, a)) + ∑ c : Fin j, ∑ a : Fin m,
        ((e.symm u).elim 0 (pointVar K₁)) ^ ((a : ℕ) + 1) *
          (∑ p, if E p u then nodeWeight yK p * yK p ^ ((κ : ℕ) + c) else 0) * v (Sum.inr (c, a)) := by
    intro v u κ
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hM, sysMatrix, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [sum_eq_single κ]
    · exact sum_congr rfl fun a _ => by rw [ite_eq_left rfl]
    · intro κ' _ hκ
      exact sum_eq_zero fun a _ => by rw [ite_eq_right hκ, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have h0 : ∀ v ∈ LinearMap.ker M.mulVecLin, ∀ κ : Fin i, v (Sum.inl (κ, 0)) = 0 := by
    intro v hv κ
    have h1 : M *ᵥ v = 0 := hv
    have h2 := (hrow v (e none) κ).symm.trans (congrFun h1 (e none, κ))
    rw [e.symm_apply_apply] at h2
    simpa [Fin.sum_univ_succ] using h2
  let φ : LinearMap.ker M.mulVecLin →ₗ[K] LinearMap.ker N.mulVecLin :=
    { toFun := fun v => ⟨fun c => Sum.elim (fun κ => v.val (Sum.inl (κ, c.2.succ))) (fun κ => v.val (Sum.inr (κ, c.2))) c.1, by
        have h1 : M *ᵥ v.val = 0 := v.property
        change N *ᵥ _ = 0
        funext r
        have h2 := (hrow v.val (e (some r.1)) r.2).symm.trans (congrFun h1 (e (some r.1), r.2))
        rw [e.symm_apply_apply, Option.elim_some, Fin.sum_univ_succ, h0 v.val v.property, mul_zero, zero_add] at h2
        refine mul_left_cancel₀ (hx r.1) ?_
        rw [Pi.zero_apply, mul_zero]
        refine Eq.trans ?_ h2
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, mul_add, mul_sum, mul_sum]
        congr 1
        · rw [sum_eq_single r.2]
          · rw [mul_sum]
            refine sum_congr rfl fun a _ => ?_
            simp only [hN, evalMatrix, vertexMatrix, Matrix.map_apply, Sum.elim_inl, ite_true, map_one,
              Fin.val_succ, pow_succ]
            ring
          · intro κ _ hκ
            rw [mul_sum]
            refine sum_eq_zero fun a _ => ?_
            simp only [hN, evalMatrix, vertexMatrix, Matrix.map_apply, Sum.elim_inl]
            rw [ite_eq_right hκ, map_zero]; ring
          · intro h; exact absurd (mem_univ _) h
        · refine sum_congr rfl fun c _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          have h3 : algebraMap K₁ K (∑ p, if E p (e (some r.1)) then nodeWeight y p * y p ^ ((r.2 : ℕ) + c) else 0) =
              ∑ p, if E p (e (some r.1)) then nodeWeight yK p * yK p ^ ((r.2 : ℕ) + c) else 0 := by
            rw [map_sum]
            refine sum_congr rfl fun p _ => ?_
            split_ifs
            · rw [map_mul, map_pow, hyK, nodeWeight_map]
            · exact map_zero _
          simp only [hN, evalMatrix, vertexMatrix, Matrix.map_apply, Sum.elim_inr, h3, pow_succ]
          ring⟩
      map_add' := fun v w => by
        apply Subtype.ext; funext c
        rcases c with ⟨c | c, a⟩ <;> rfl
      map_smul' := fun r v => by
        apply Subtype.ext; funext c
        rcases c with ⟨c | c, a⟩ <;> rfl }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ∀ c, (φ v).val c = 0 := fun c => congrFun (congrArg Subtype.val hv) c
    apply Subtype.ext; funext c
    rcases c with ⟨κ, a⟩ | ⟨κ, a⟩
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact h0 v.val v.property κ
      · exact h1 (Sum.inl κ, a)
    · exact h1 (Sum.inr κ, a)
  have h1 : finrank K (LinearMap.ker M.mulVecLin) ≤ finrank K (LinearMap.ker N.mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective hφ
  have h2 : N.rank + finrank K (LinearMap.ker N.mulVecLin) = (i + j) * m := by
    have h3 := rank_add_ker N
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h3
    exact h3
  change finrank K (LinearMap.ker M.mulVecLin) + N.rank ≤ _
  omega

/-- The rank of the pairing if one of the vertices has the number zero. -/
theorem rank_cross_withZero (y : H → K₁) (E : H → Option R → Prop) {i k j m : ℕ} (hk : 1 ≤ k)
    (hR : Fintype.card R = m + k) : j * m + evalRank (vertexMatrix y (fun p v => E p (some v)) i j) m ≤
      (crossMatrix (withZero (pointVar K₁ : R → PointField K₁ R)) (fun p => algebraMap K₁ (PointField K₁ R) (y p)) E i k j m).rank +
        (i + j) * m := by
  have hx : Function.Injective (withZero (pointVar K₁ : R → PointField K₁ R)) := by
    refine withZero_injective (fun u w h => MvPolynomial.X_injective
      (IsFractionRing.injective (MvPolynomial R K₁) (PointField K₁ R) h)) fun u h => ?_
    exact MvPolynomial.X_ne_zero u (R := K₁)
      (IsFractionRing.injective (MvPolynomial R K₁) (PointField K₁ R) (h.trans (map_zero _).symm))
  have h1 := finrank_ker_cross_le hx (fun p => algebraMap K₁ (PointField K₁ R) (y p)) E (i := i) (j := j) hk
    (by rw [Fintype.card_option, hR])
  have h2 := finrank_ker_sys_le_eval y E i j m (Equiv.refl (Option R))
  have h3 := rank_add_ker (crossMatrix (withZero (pointVar K₁ : R → PointField K₁ R))
    (fun p => algebraMap K₁ (PointField K₁ R) (y p)) E i k j m)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3
  have h4 := (Nat.add_le_add_right h1 (evalRank (vertexMatrix y (fun p v => E p (some v)) i j) m)).trans h2
  omega

end Kernel

section System

variable {R H : Type} [Fintype R] [Fintype H]

/-- The system of linear equations. The unknowns are vectors on `H ⊕ Fin i`, one for every power of the number in `R`. -/
def systemMatrix {A R H : Type} [CommRing A] (x : R → A) (y : H → A) (E : H → R → Prop) (i m : ℕ) :
    Matrix ((Fin i × Fin m) ⊕ (R × Fin i)) ((H ⊕ Fin i) × Fin m) A := fun r c =>
  Sum.elim (fun r => Sum.elim (fun p => if c.2 = r.2 then y p ^ (r.1 : ℕ) else 0) (fun _ => 0) c.1)
    (fun r => x r.1 ^ (c.2 : ℕ) * Sum.elim (fun p => if E p r.1 then y p ^ (r.2 : ℕ) else 0) (fun κ => if κ = r.2 then 1 else 0) c.1) r

theorem systemMatrix_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : R → A) (y : H → A) (E : H → R → Prop)
    (i m : ℕ) : (systemMatrix x y E i m).map φ = systemMatrix (fun u => φ (x u)) (fun p => φ (y p)) E i m := by
  ext r c
  rcases r with r | r <;> rcases c with ⟨c | c, d⟩ <;>
    simp only [systemMatrix, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr, map_zero, map_mul, map_pow]
  · split_ifs
    · exact map_pow _ _ _
    · exact map_zero _
  · congr 1
    split_ifs
    · exact map_pow _ _ _
    · exact map_zero _
  · congr 1
    split_ifs
    · exact map_one _
    · exact map_zero _

/-- All numbers together have no algebraic relations. -/
theorem numbers_all (R H : Type) : ∃ g : MvPolynomial (R ⊕ H) (ZMod 2) →+* PairField R H, Function.Injective g ∧
    (∀ u, g (MvPolynomial.X (Sum.inl u)) = pointVar (InnerField H) u) ∧ ∀ p, g (MvPolynomial.X (Sum.inr p)) = innerNumber R p := by
  let g₁ : MvPolynomial (R ⊕ H) (ZMod 2) →+* MvPolynomial R (MvPolynomial H (ZMod 2)) :=
    (MvPolynomial.sumRingEquiv (ZMod 2) R H).toRingHom
  let g₂ : MvPolynomial R (MvPolynomial H (ZMod 2)) →+* MvPolynomial R (InnerField H) :=
    MvPolynomial.map (algebraMap (MvPolynomial H (ZMod 2)) (InnerField H))
  refine ⟨(algebraMap (MvPolynomial R (InnerField H)) (PairField R H)).comp (g₂.comp g₁), ?_, fun u => ?_, fun p => ?_⟩
  · exact (IsFractionRing.injective (MvPolynomial R (InnerField H)) (PairField R H)).comp
      ((MvPolynomial.map_injective _ (IsFractionRing.injective (MvPolynomial H (ZMod 2)) (InnerField H))).comp
        (MvPolynomial.sumRingEquiv (ZMod 2) R H).injective)
  · have h1 : g₁ (MvPolynomial.X (Sum.inl u)) = MvPolynomial.X u := MvPolynomial.sumRingEquiv_X_inl _ _ _ u
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    change algebraMap _ _ (MvPolynomial.map _ (MvPolynomial.X u)) = _
    rw [MvPolynomial.map_X]; rfl
  · have h1 : g₁ (MvPolynomial.X (Sum.inr p)) = MvPolynomial.C (MvPolynomial.X p) := MvPolynomial.sumRingEquiv_X_inr _ _ _ p
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    change algebraMap _ _ (MvPolynomial.map _ (MvPolynomial.C (MvPolynomial.X p))) = _
    rw [MvPolynomial.map_C]
    exact (IsScalarTower.algebraMap_apply (InnerField H) (MvPolynomial R (InnerField H)) (PairField R H) _).symm

/-- A matrix with only the zero solution has full rank. -/
theorem rank_of_trivial_kernel {K a b : Type} [Field K] [Fintype a] [Fintype b] {M : Matrix a b K}
    (h : ∀ v, M *ᵥ v = 0 → v = 0) : M.rank = Fintype.card b := by
  have h1 := rank_add_ker M
  have h2 : LinearMap.ker M.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => h v hv
  rw [h2, finrank_bot, add_zero] at h1
  exact h1

theorem trivial_kernel_of_rank {K a b : Type} [Field K] [Fintype a] [Fintype b] {M : Matrix a b K}
    (h : Fintype.card b ≤ M.rank) : ∀ v, M *ᵥ v = 0 → v = 0 := by
  have h1 := rank_add_ker M
  have h2 : finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
  have h3 := Submodule.finrank_eq_zero.mp h2
  intro v hv
  have h4 : v ∈ LinearMap.ker M.mulVecLin := hv
  rw [h3] at h4
  exact (Submodule.mem_bot K).mp h4

/-- **The pairing has full rank if the system has only the zero solution at a special point.** The numbers at the special point do
not have to be different. -/
theorem pairRank_of_system {K : Type} [Field K] [Algebra (ZMod 2) K] (x : R → K) (y : H → K) (E : H → R → Prop) {i k j m : ℕ}
    (hk : 1 ≤ k) (hR : Fintype.card R = m + k) (hH : Fintype.card H = i + j)
    (h : ∀ v, systemMatrix x y E i m *ᵥ v = 0 → v = 0) : j * m ≤ pairRank E i k j m := by
  -- the system for independent numbers
  obtain ⟨g, hg, hgx, hgy⟩ := numbers_all R H
  let Y : H → PairField R H := innerNumber R
  have h1 := rank_map_le_injective (MvPolynomial.aeval (R := ZMod 2) (Sum.elim x y)).toRingHom hg
    (systemMatrix (fun u => MvPolynomial.X (Sum.inl u)) (fun p => MvPolynomial.X (Sum.inr p)) E i m)
  rw [systemMatrix_map, systemMatrix_map] at h1
  have h2 : (fun u : R => (MvPolynomial.aeval (R := ZMod 2) (Sum.elim x y)).toRingHom (MvPolynomial.X (Sum.inl u))) = x :=
    funext fun u => MvPolynomial.aeval_X _ _
  have h3 : (fun p : H => (MvPolynomial.aeval (R := ZMod 2) (Sum.elim x y)).toRingHom (MvPolynomial.X (Sum.inr p))) = y :=
    funext fun p => MvPolynomial.aeval_X _ _
  rw [h2, h3, funext hgx, funext hgy, rank_of_trivial_kernel h] at h1
  have h4 := trivial_kernel_of_rank h1
  -- the numbers of the cluster
  have hY : Function.Injective Y := by
    obtain ⟨g₂, hg₂, hx₂⟩ := numbers_inner R H
    exact (injective_of_numbers hg₂ hx₂).1
  have hYw : ∀ p, algebraMap (InnerField H) (PairField R H) (nodeWeight (fun p => (pointVar (ZMod 2) p : InnerField H)) p) =
      nodeWeight Y p := fun p => (nodeWeight_map _ p).symm
  -- the equations for the coefficients
  have h5 : ∀ v, evalMatrix (pointVar (InnerField H)) (fun u => (vertexMatrix (fun p => (pointVar (ZMod 2) p : InnerField H)) E i j
      u).map (algebraMap (InnerField H) (PairField R H))) m *ᵥ v = 0 → v = 0 := by
    intro v hv
    let w : (H ⊕ Fin i) × Fin m → PairField R H := fun c =>
      Sum.elim (fun p => nodeWeight Y p * ∑ l : Fin j, v (Sum.inr l, c.2) * Y p ^ (l : ℕ)) (fun κ => v (Sum.inl κ, c.2)) c.1
    have hw : w = 0 := by
      refine h4 w ?_
      funext r
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
      rcases r with ⟨κ, d⟩ | ⟨u, κ⟩
      · simp only [systemMatrix, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, Pi.zero_apply, w]
        have h6 : ∀ p, ∑ d', (if d' = d then Y p ^ (κ : ℕ) else 0) * (nodeWeight Y p * ∑ l : Fin j, v (Sum.inr l, d') * Y p ^ (l : ℕ)) =
            ∑ l : Fin j, v (Sum.inr l, d) * (nodeWeight Y p * Y p ^ ((κ : ℕ) + l)) := by
          intro p
          rw [sum_eq_single d]
          · rw [ite_eq_left rfl, mul_sum, mul_sum]
            exact sum_congr rfl fun l _ => by rw [pow_add]; ring
          · intro d' _ hd'; rw [ite_eq_right hd', zero_mul]
          · intro h'; exact absurd (mem_univ _) h'
        rw [sum_congr rfl fun p _ => h6 p, sum_comm]
        refine sum_eq_zero fun l _ => ?_
        rw [← mul_sum, sum_nodeWeight_pow hY (by have := κ.isLt; have := l.isLt; omega), mul_zero]
      · have h7 := congrFun hv (u, κ)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.zero_apply] at h7
        rw [Pi.zero_apply, ← h7, add_comm]
        congr 1
        · refine sum_congr rfl fun κ' _ => sum_congr rfl fun d _ => ?_
          simp only [systemMatrix, evalMatrix, vertexMatrix, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr, w]
          split_ifs
          · rw [map_one]
          · rw [map_zero]
        · simp only [systemMatrix, evalMatrix, vertexMatrix, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr, w, map_sum]
          have h8 : ∀ p, ∑ d : Fin m, pointVar (InnerField H) u ^ (d : ℕ) * (if E p u then Y p ^ (κ : ℕ) else 0) *
              (nodeWeight Y p * ∑ l : Fin j, v (Sum.inr l, d) * Y p ^ (l : ℕ)) =
              ∑ l : Fin j, ∑ d : Fin m, pointVar (InnerField H) u ^ (d : ℕ) *
                (if E p u then nodeWeight Y p * Y p ^ ((κ : ℕ) + l) else 0) * v (Sum.inr l, d) := by
            intro p
            rw [sum_comm]
            refine sum_congr rfl fun d _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun l _ => ?_
            by_cases hE : E p u
            · rw [ite_eq_left hE, ite_eq_left hE, pow_add]; ring
            · rw [ite_eq_right hE, ite_eq_right hE]; ring
          rw [sum_congr rfl fun p _ => h8 p, sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun d _ => ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun p _ => ?_
          congr 2
          by_cases hE : E p u
          · rw [ite_eq_left hE, ite_eq_left hE, map_mul, map_pow, hYw]; rfl
          · rw [ite_eq_right hE, ite_eq_right hE, map_zero]
    -- the coefficients are zero
    have h9 : ∀ d l, v (Sum.inr l, d) = 0 := by
      intro d l
      have hcard : Fintype.card (Fin j) ≤ Fintype.card H := by rw [Fintype.card_fin, hH]; omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
      refine congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun l => v (Sum.inr l, d))
        (f := fun l => Y (f l)) (hY.comp f.injective) fun l => ?_) l
      have h10 := congrFun hw (Sum.inl (f l), d)
      exact (mul_eq_zero.mp h10).resolve_left (nodeWeight_ne_zero hY _)
    funext c
    rcases c with ⟨κ | l, d⟩
    · exact congrFun hw (Sum.inr κ, d)
    · exact h9 d l
  have h6 := rank_of_trivial_kernel h5
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h6
  have h7 := rank_cross_withZero (R := R) (fun p : H => (pointVar (ZMod 2) p : InnerField H)) (fun p u => u.elim False (E p))
    (i := i) (j := j) hk hR
  have h8 : evalRank (vertexMatrix (fun p : H => (pointVar (ZMod 2) p : InnerField H)) E i j) m = (i + j) * m := h6
  change j * m + evalRank (vertexMatrix (fun p => (pointVar (ZMod 2) p : InnerField H)) E i j) m ≤ pairRank E i k j m + _ at h7
  omega

end System

end OddCrossing
