import OddCrossing.Transfer.Descent

/-! The dimension of the kernel is at most `k` times the sum of the dimensions of the local solution spaces. -/

noncomputable section
open Polynomial Finset Module
open scoped Classical BigOperators

namespace OddCrossing

variable {A B E K : Type*} [Fintype E] [Field K]

namespace Frame

variable {F : Frame A B E K}

theorem kern_le_pi (k : ℕ) : F.kern k ≤ Submodule.pi Set.univ fun _ => Bi K k F.q :=
  fun _ hz g _ => hz.1 g

instance finite_kern (k : ℕ) : FiniteDimensional K (F.kern k) := by
  have h : FiniteDimensional K (Submodule.pi Set.univ fun _ : E => Bi K k F.q) := by
    let f : (Submodule.pi Set.univ fun _ : E => Bi K k F.q) →ₗ[K] (E → Bi K k F.q) :=
      { toFun := fun z g => ⟨z.val g, z.property g (Set.mem_univ g)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have := isNoetherian_of_isNoetherianRing_of_finite K (E → Bi K k F.q)
    refine Module.Finite.of_injective f fun z z' h => ?_
    apply Subtype.ext; funext g
    exact congrArg Subtype.val (congrFun h g)
  exact Submodule.finiteDimensional_of_le (kern_le_pi k)

instance finite_loc (i : A) : FiniteDimensional K (F.loc i) := by
  let f : F.loc i →ₗ[K] (E → degreeLT K F.q) :=
    { toFun := fun Z g => ⟨Z.val g, mem_degreeLT.mpr (Z.property.2.1 g).degree_lt⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : FiniteDimensional K (degreeLT K F.q) := (degreeLTEquiv K F.q).symm.finiteDimensional
  have := isNoetherian_of_isNoetherianRing_of_finite K (E → degreeLT K F.q)
  refine Module.Finite.of_injective f fun Z Z' h => ?_
  apply Subtype.ext; funext g
  exact congrArg Subtype.val (congrFun h g)

variable [Fintype A]

theorem finrank_kern_succ (hF : F.Valid) (hdeg : ∀ i, F.q + 1 ≤ (univ.filter fun g => F.a g = i).card) {k : ℕ}
    (hk : k + 1 ≤ F.p) : finrank K (F.kern (k + 1)) ≤ ∑ i, finrank K (F.loc i) + finrank K (F.kern k) := by
  -- the restrictions to the vertices of `A`
  let R : F.kern (k + 1) →ₗ[K] ((i : A) → F.loc i) :=
    LinearMap.pi fun i => ((F.restr i).comp (F.kern (k + 1)).subtype).codRestrict _
      fun z => restr_mem hF hk z.property i
  have h1 : finrank K (LinearMap.range R) ≤ ∑ i, finrank K (F.loc i) := by
    rw [← finrank_pi_fintype]; exact Submodule.finrank_le _
  -- multiplication by the linear factors
  let μ : (E → K[X][X]) →ₗ[K] (E → K[X][X]) :=
    { toFun := fun z g => (X - C (C (F.x g))) * z g
      map_add' := fun z z' => by funext g; simp only [Pi.add_apply, mul_add]
      map_smul' := fun c z => by funext g; simp only [Pi.smul_apply, mul_smul_comm, RingHom.id_apply] }
  have h2 : finrank K (LinearMap.ker R) ≤ finrank K (F.kern k) := by
    have h3 : (LinearMap.ker R).map (F.kern (k + 1)).subtype ≤ (F.kern k).map μ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', h4⟩ := descent hF hk z.property hdeg (fun i => by
        have h5 := congrFun (LinearMap.mem_ker.mp hz) i
        exact congrArg Subtype.val h5)
      exact ⟨z', hz', (funext h4).symm⟩
    calc finrank K (LinearMap.ker R) = finrank K ((LinearMap.ker R).map (F.kern (k + 1)).subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ ≤ finrank K ((F.kern k).map μ) := Submodule.finrank_mono h3
      _ ≤ finrank K (F.kern k) := Submodule.finrank_map_le _ _
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := F.kern (k + 1)) (V₂ := (i : A) → F.loc i) R
  omega

theorem finrank_kern (hF : F.Valid) (hdeg : ∀ i, F.q + 1 ≤ (univ.filter fun g => F.a g = i).card) :
    ∀ k ≤ F.p, finrank K (F.kern k) ≤ k * ∑ i, finrank K (F.loc i) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h : F.kern 0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      funext g
      ext1 m
      exact (hz.1 g).1 m (Nat.zero_le m)
    rw [h, finrank_bot]; simp
  | succ k ih =>
    intro hk
    have h1 := finrank_kern_succ hF hdeg hk
    have h2 := ih (by omega)
    rw [Nat.succ_mul]
    omega

end Frame

end OddCrossing
