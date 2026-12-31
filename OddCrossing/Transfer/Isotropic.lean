import OddCrossing.Transfer.Kernel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The space of families, the evaluation at the pairs of edges, and isotropic subspaces. -/

noncomputable section
open Polynomial Finset Module
open scoped Classical BigOperators

namespace OddCrossing

/-- An isotropic subspace has at most half of the dimension. -/
theorem finrank_isotropic {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (hw : ∀ i, w i ≠ 0) (σ : ι → ι)
    (hσ : ∀ i, σ (σ i) = i) (R : Submodule K (ι → K)) (h : ∀ v ∈ R, ∀ v' ∈ R, ∑ i, w i * v i * v' (σ i) = 0) :
    2 * finrank K R ≤ Fintype.card ι := by
  let β : (ι → K) →ₗ[K] Dual K (ι → K) := LinearMap.mk₂ K (fun v' v => ∑ i, w i * v i * v' (σ i))
    (fun v v' u => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun c v u => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)
    (fun v u u' => by simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (fun c v u => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)
  have hβ : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro v' hv'
    funext i
    have h1 := LinearMap.congr_fun hv' (Pi.single (σ i) 1)
    change ∑ i', w i' * (Pi.single (σ i) 1 : ι → K) i' * v' (σ i') = 0 at h1
    rw [sum_eq_single (σ i)] at h1
    · rw [Pi.single_eq_same, mul_one, hσ] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hw _)
    · intro i' _ hi'; rw [Pi.single_eq_of_ne hi']; ring
    · intro h'; exact absurd (mem_univ _) h'
  have h1 : R.map β ≤ R.dualAnnihilator := by
    rintro _ ⟨v', hv', rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun v hv => h v hv v' hv'
  have h2 := Submodule.finrank_mono h1
  rw [← (Submodule.equivMapOfInjective β hβ R).finrank_eq] at h2
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [finrank_fintype_fun_eq_card] at h3
  omega

variable {A B E K : Type*} [Fintype E] [Field K]

namespace Frame

variable (F : Frame A B E K)

/-- The matrix of the conditions for a stress. -/
def mom : Matrix (A × Fin (F.q + 1) ⊕ B × Fin (F.p + 1)) E K := fun i g =>
  match i with
  | .inl (i, c) => if F.a g = i then F.y g ^ (c : ℕ) else 0
  | .inr (j, c) => if F.b g = j then F.x g ^ (c : ℕ) else 0

/-- The space of stresses. -/
def lam : Submodule K (E → K) := LinearMap.ker F.mom.mulVecLin

variable {F}

theorem lam_le : F.lam ≤ F.stress K := by
  intro z hz
  have h : ∀ i, ∑ g, F.mom i g * z g = 0 := fun i => congrFun (LinearMap.mem_ker.mp hz) i
  refine ⟨fun i c hc => ?_, fun j c hc => ?_⟩
  · have := h (.inl (i, ⟨c, Nat.lt_succ_of_le hc⟩))
    simp only [mom, ite_mul, zero_mul] at this
    rw [sum_filter]; exact this
  · have := h (.inr (j, ⟨c, Nat.lt_succ_of_le hc⟩))
    simp only [mom, ite_mul, zero_mul] at this
    rw [sum_filter]; exact this

variable (F) in
/-- The families of stresses. -/
abbrev Fam : Type _ := Fin F.p → Fin F.q → F.lam

variable (F) in
/-- The polynomials that belong to a family. -/
def fam : F.Fam →ₗ[K] (E → K[X][X]) where
  toFun z g := toPoly F.p F.q fun α β => (z α β).val g
  map_add' z z' := by
    funext g
    rw [Pi.add_apply, ← map_add]; rfl
  map_smul' c z := by
    funext g
    rw [Pi.smul_apply, ← map_smul]; rfl

theorem fam_apply (z : F.Fam) (g : E) : F.fam z g = toPoly F.p F.q fun α β => (z α β).val g := rfl

theorem fam_injective : Function.Injective F.fam := by
  intro z z' h
  funext α β
  apply Subtype.ext; funext g
  exact congrFun (congrFun (toPoly_injective _ _ (congrFun h g)) α) β

theorem fam_mem (z : F.Fam) (g : E) : F.fam z g ∈ Bi K F.p F.q := toPoly_mem _

theorem fam_stress (z : F.Fam) : F.fam z ∈ F.stress K[X][X] := by
  refine ⟨fun i c hc => ?_, fun j c hc => ?_⟩
  · simp only [fam_apply, ← map_smul, ← map_sum]
    rw [← map_zero (toPoly F.p F.q)]
    congr 1; funext α β
    rw [Finset.sum_apply, Finset.sum_apply]
    exact (lam_le (z α β).property).1 i c hc
  · simp only [fam_apply, ← map_smul, ← map_sum]
    rw [← map_zero (toPoly F.p F.q)]
    congr 1; funext α β
    rw [Finset.sum_apply, Finset.sum_apply]
    exact (lam_le (z α β).property).2 j c hc

theorem at2_fam (z : F.Fam) (u v : K) (g : E) :
    at2 u v (F.fam z g) = ∑ i : Fin F.p × Fin F.q, (z i.1 i.2).val g * u ^ (i.1 : ℕ) * v ^ (i.2 : ℕ) := by
  rw [fam_apply, at2_toPoly, Fintype.sum_prod_type]

theorem stress_cycle' {z : E → K} (hz : z ∈ F.stress K) {c d : ℕ} (hc : c ≤ F.p) (hd : d ≤ F.q) :
    (∀ i, ∑ g with F.a g = i, F.x g ^ c * F.y g ^ d * z g = 0) ∧
      ∀ j, ∑ g with F.b g = j, F.x g ^ c * F.y g ^ d * z g = 0 := by
  constructor
  · intro i
    have h : ∀ g ∈ univ.filter fun g => F.a g = i, F.x g ^ c * F.y g ^ d * z g = F.t i ^ c * (F.y g ^ d • z g) := by
      intro g hg
      rw [x, (mem_filter.mp hg).2, smul_eq_mul, mul_assoc]
    rw [sum_congr rfl h, ← mul_sum, hz.1 i d hd, mul_zero]
  · intro j
    have h : ∀ g ∈ univ.filter fun g => F.b g = j, F.x g ^ c * F.y g ^ d * z g = F.s j ^ d * (F.x g ^ c • z g) := by
      intro g hg
      rw [y, (mem_filter.mp hg).2, smul_eq_mul]; ring
    rw [sum_congr rfl h, ← mul_sum, hz.2 j c hc, mul_zero]

variable [Fintype A] [Fintype B]

/-- The pairing of two cycles is zero. -/
theorem pairing_zero (hF : F.Valid) {z z' : E → K} (h1 : ∀ i, ∑ g with F.a g = i, z g = 0)
    (h2 : ∀ j, ∑ g with F.b g = j, z g = 0) (h1' : ∀ i, ∑ g with F.a g = i, z' g = 0)
    (h2' : ∀ j, ∑ g with F.b g = j, z' g = 0) : ∑ f, ∑ g, F.J f g * (z f * z' g) = 0 := by
  have h3 : ∀ f, ∑ g, F.J f g * (z f * z' g) =
      (∑ g, F.wA (F.a f) g * z' g) * z f + (∑ g, F.wB (F.b f) g * z' g) * z f := by
    intro f
    rw [← add_mul, ← hF.pot z' h1' h2' f, sum_mul]
    apply sum_congr rfl; intro g _; ring
  simp_rw [h3]
  rw [sum_add_distrib, ← sum_fiberwise univ F.a, ← sum_fiberwise univ F.b (fun f => (∑ g, F.wB (F.b f) g * z' g) * z f)]
  have h4 : ∀ i, ∑ f with F.a f = i, (∑ g, F.wA (F.a f) g * z' g) * z f = 0 := by
    intro i
    have : ∀ f ∈ univ.filter fun f => F.a f = i, (∑ g, F.wA (F.a f) g * z' g) * z f = (∑ g, F.wA i g * z' g) * z f :=
      fun f hf => by rw [(mem_filter.mp hf).2]
    rw [sum_congr rfl this, ← mul_sum, h1 i, mul_zero]
  have h5 : ∀ j, ∑ f with F.b f = j, (∑ g, F.wB (F.b f) g * z' g) * z f = 0 := by
    intro j
    have : ∀ f ∈ univ.filter fun f => F.b f = j, (∑ g, F.wB (F.b f) g * z' g) * z f = (∑ g, F.wB j g * z' g) * z f :=
      fun f hf => by rw [(mem_filter.mp hf).2]
    rw [sum_congr rfl this, ← mul_sum, h2 j, mul_zero]
  simp_rw [h4, h5]
  simp

theorem sum_expand {I : Type*} [Fintype I] (k : E → E → K) (u v : I → E → E → K) :
    ∑ f, ∑ g, k f g * ((∑ i, u i f g) * ∑ i, v i f g) = ∑ i, ∑ i', ∑ f, ∑ g, k f g * (u i f g * v i' f g) := by
  simp_rw [sum_mul_sum, mul_sum]
  calc ∑ f, ∑ g, ∑ i, ∑ i', k f g * (u i f g * v i' f g)
      = ∑ f, ∑ i, ∑ g, ∑ i', k f g * (u i f g * v i' f g) := sum_congr rfl fun f _ => sum_comm
    _ = ∑ i, ∑ f, ∑ g, ∑ i', k f g * (u i f g * v i' f g) := sum_comm
    _ = ∑ i, ∑ f, ∑ i', ∑ g, k f g * (u i f g * v i' f g) :=
        sum_congr rfl fun i _ => sum_congr rfl fun f _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

/-- The values of two families are orthogonal. -/
theorem isotropic (hF : F.Valid) (z z' : F.Fam) :
    ∑ f, ∑ g, F.J f g * ((F.x f - F.x g) * (F.y f - F.y g)) *
      (at2 (F.x f) (F.y f) (F.fam z g) * at2 (F.x g) (F.y g) (F.fam z' f)) = 0 := by
  simp_rw [at2_fam]
  rw [sum_expand (fun f g => F.J f g * ((F.x f - F.x g) * (F.y f - F.y g)))
    (fun (i : Fin F.p × Fin F.q) f g => (z i.1 i.2).val g * F.x f ^ (i.1 : ℕ) * F.y f ^ (i.2 : ℕ))
    (fun (i : Fin F.p × Fin F.q) f g => (z' i.1 i.2).val f * F.x g ^ (i.1 : ℕ) * F.y g ^ (i.2 : ℕ))]
  apply sum_eq_zero; rintro ⟨α, β⟩ _
  apply sum_eq_zero; rintro ⟨α', β'⟩ _
  have hz := lam_le (z α β).property
  have hz' := lam_le (z' α' β').property
  have key : ∀ c ≤ F.p, ∀ d ≤ F.q, ∀ c' ≤ F.p, ∀ d' ≤ F.q, ∑ f, ∑ g, F.J f g *
      ((F.x f ^ c * F.y f ^ d * (z' α' β').val f) * (F.x g ^ c' * F.y g ^ d' * (z α β).val g)) = 0 := by
    intro c hc d hd c' hc' d' hd'
    exact pairing_zero hF (stress_cycle' hz' hc hd).1 (stress_cycle' hz' hc hd).2 (stress_cycle' hz hc' hd').1
      (stress_cycle' hz hc' hd').2
  have k1 := key (α + 1) α.isLt (β + 1) β.isLt α' α'.isLt.le β' β'.isLt.le
  have k2 := key (α + 1) α.isLt β β.isLt.le α' α'.isLt.le (β' + 1) β'.isLt
  have k3 := key α α.isLt.le (β + 1) β.isLt (α' + 1) α'.isLt β' β'.isLt.le
  have k4 := key α α.isLt.le β β.isLt.le (α' + 1) α'.isLt (β' + 1) β'.isLt
  calc _ = ∑ f, ∑ g, F.J f g * ((F.x f ^ ((α : ℕ) + 1) * F.y f ^ ((β : ℕ) + 1) * (z' α' β').val f) *
            (F.x g ^ (α' : ℕ) * F.y g ^ (β' : ℕ) * (z α β).val g)) -
          ∑ f, ∑ g, F.J f g * ((F.x f ^ ((α : ℕ) + 1) * F.y f ^ (β : ℕ) * (z' α' β').val f) *
            (F.x g ^ (α' : ℕ) * F.y g ^ ((β' : ℕ) + 1) * (z α β).val g)) -
          ∑ f, ∑ g, F.J f g * ((F.x f ^ (α : ℕ) * F.y f ^ ((β : ℕ) + 1) * (z' α' β').val f) *
            (F.x g ^ ((α' : ℕ) + 1) * F.y g ^ (β' : ℕ) * (z α β).val g)) +
          ∑ f, ∑ g, F.J f g * ((F.x f ^ (α : ℕ) * F.y f ^ (β : ℕ) * (z' α' β').val f) *
            (F.x g ^ ((α' : ℕ) + 1) * F.y g ^ ((β' : ℕ) + 1) * (z α β).val g)) := by
        simp_rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro f _
        apply sum_congr rfl; intro g _
        ring
    _ = 0 := by rw [k1, k2, k3, k4]; ring

variable (F) in
/-- The ordered pairs of independent edges with an intersection. -/
abbrev Cross : Type _ := {fg : E × E // F.a fg.1 ≠ F.a fg.2 ∧ F.b fg.1 ≠ F.b fg.2 ∧ F.J fg.1 fg.2 ≠ 0}

variable (F) in
/-- The values of a family at these pairs. -/
def ev : F.Fam →ₗ[K] (F.Cross → K) where
  toFun z fg := at2 (F.x fg.val.1) (F.y fg.val.1) (F.fam z fg.val.2)
  map_add' z z' := by funext fg; simp only [map_add, Pi.add_apply]
  map_smul' c z := by funext fg; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem finrank_ev (hF : F.Valid) : 2 * finrank K (LinearMap.range F.ev) ≤ Fintype.card F.Cross := by
  apply finrank_isotropic (fun fg : F.Cross => F.J fg.val.1 fg.val.2 *
    ((F.x fg.val.1 - F.x fg.val.2) * (F.y fg.val.1 - F.y fg.val.2)))
    (fun fg => mul_ne_zero fg.property.2.2 (mul_ne_zero
      (sub_ne_zero.mpr fun h => fg.property.1 (hF.t_inj h)) (sub_ne_zero.mpr fun h => fg.property.2.1 (hF.s_inj h))))
    (fun fg => ⟨(fg.val.2, fg.val.1), Ne.symm fg.property.1, Ne.symm fg.property.2.1, by
      rw [hF.symm _ _ (Ne.symm fg.property.1) (Ne.symm fg.property.2.1)]; exact fg.property.2.2⟩)
    (fun fg => rfl)
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  refine Eq.trans ?_ (isotropic hF z z')
  rw [← Fintype.sum_prod_type (f := fun fg : E × E => F.J fg.1 fg.2 * ((F.x fg.1 - F.x fg.2) * (F.y fg.1 - F.y fg.2)) *
      (at2 (F.x fg.1) (F.y fg.1) (F.fam z fg.2) * at2 (F.x fg.2) (F.y fg.2) (F.fam z' fg.1)))]
  have h1 : ∀ fg : F.Cross, F.J fg.val.1 fg.val.2 * ((F.x fg.val.1 - F.x fg.val.2) * (F.y fg.val.1 - F.y fg.val.2)) *
      F.ev z fg * F.ev z' ⟨(fg.val.2, fg.val.1), Ne.symm fg.property.1, Ne.symm fg.property.2.1, by
        rw [hF.symm _ _ (Ne.symm fg.property.1) (Ne.symm fg.property.2.1)]; exact fg.property.2.2⟩ =
      F.J fg.val.1 fg.val.2 * ((F.x fg.val.1 - F.x fg.val.2) * (F.y fg.val.1 - F.y fg.val.2)) *
        (at2 (F.x fg.val.1) (F.y fg.val.1) (F.fam z fg.val.2) *
          at2 (F.x fg.val.2) (F.y fg.val.2) (F.fam z' fg.val.1)) := fun fg => mul_assoc _ _ _
  rw [sum_congr rfl fun fg _ => h1 fg]
  rw [← Finset.sum_subtype (univ.filter fun fg : E × E => F.a fg.1 ≠ F.a fg.2 ∧ F.b fg.1 ≠ F.b fg.2 ∧ F.J fg.1 fg.2 ≠ 0)
    (by simp) (fun fg : E × E => F.J fg.1 fg.2 * ((F.x fg.1 - F.x fg.2) * (F.y fg.1 - F.y fg.2)) *
      (at2 (F.x fg.1) (F.y fg.1) (F.fam z fg.2) * at2 (F.x fg.2) (F.y fg.2) (F.fam z' fg.1))), sum_filter]
  apply sum_congr rfl; rintro ⟨f, g⟩ _
  split_ifs with h
  · rfl
  · simp only [not_and_or, not_not] at h
    rcases h with h | h | h
    · rw [show F.x f = F.x g by rw [x, x, h]]; ring
    · rw [show F.y f = F.y g by rw [y, y, h]]; ring
    · rw [h]; ring

end Frame

end OddCrossing
