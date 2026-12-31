import OddCrossing.Transfer.LocalForm

/-! The dimension of the radical does not get larger in a larger field, and it does not depend on the names of the
vertices. -/

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

variable {K₀ K ι κ : Type} [Field K₀] [Field K] [Fintype ι] [Fintype κ]

theorem radical_reindex (e : ι ≃ κ) (x : κ → K) (L : κ → κ → Prop) (m n : ℕ) :
    radical (fun i => x (e i)) (fun i j => L (e i) (e j)) m n = radical x L m n := by
  have hw : ∀ i, nodeWeight (fun i => x (e i)) i = nodeWeight x (e i) := by
    intro i
    unfold nodeWeight
    congr 1
    have h : univ.erase (e i) = (univ.erase i).map e.toEmbedding := by
      ext j; simp
    rw [h, prod_map]; rfl
  have h : ∀ P Q : Fin m → Fin n → K, localForm (fun i => x (e i)) (fun i j => L (e i) (e j)) P Q = localForm x L P Q := by
    intro P Q
    unfold localForm
    rw [← e.sum_comp]
    apply sum_congr rfl; intro i _
    rw [← e.sum_comp]
    apply sum_congr rfl; intro j _
    simp only [hw, ne_eq, e.injective.eq_iff]
  ext P
  exact ⟨fun hP Q => by rw [← h]; exact hP Q, fun hP Q => by rw [h]; exact hP Q⟩

section Algebra

variable [Algebra K₀ K]

theorem nodeWeight_map (x : ι → K₀) (i : ι) :
    nodeWeight (fun i => algebraMap K₀ K (x i)) i = algebraMap K₀ K (nodeWeight x i) := by
  simp only [nodeWeight, map_inv₀, map_prod, map_sub]

theorem value_map {m n : ℕ} (P : Fin m → Fin n → K₀) (x y : K₀) :
    value (fun a b => algebraMap K₀ K (P a b)) (algebraMap K₀ K x) (algebraMap K₀ K y) = algebraMap K₀ K (value P x y) := by
  simp only [value, map_sum, map_mul, map_pow]

/-- A coordinate of the value. -/
theorem coord_value (l : K →ₗ[K₀] K₀) {m n : ℕ} (P : Fin m → Fin n → K) (x y c : K₀) :
    l (algebraMap K₀ K c * value P (algebraMap K₀ K x) (algebraMap K₀ K y)) = c * value (fun a b => l (P a b)) x y := by
  simp only [value, mul_sum, map_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  have h : algebraMap K₀ K c * (P a b * algebraMap K₀ K x ^ (a : ℕ) * algebraMap K₀ K y ^ (b : ℕ)) =
      (c * x ^ (a : ℕ) * y ^ (b : ℕ)) • P a b := by
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]; ring
  rw [h, map_smul, smul_eq_mul]; ring

theorem coord_localForm (l : K →ₗ[K₀] K₀) (x : ι → K₀) (L : ι → ι → Prop) {m n : ℕ} (P : Fin m → Fin n → K)
    (Q : Fin m → Fin n → K₀) :
    l (localForm (fun i => algebraMap K₀ K (x i)) L P fun a b => algebraMap K₀ K (Q a b)) =
      localForm x L (fun a b => l (P a b)) Q := by
  unfold localForm
  simp only [map_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  split_ifs
  · rw [nodeWeight_map, nodeWeight_map, value_map]
    have h : algebraMap K₀ K (nodeWeight x i) * algebraMap K₀ K (nodeWeight x j) *
        (algebraMap K₀ K (x i) - algebraMap K₀ K (x j)) * value P (algebraMap K₀ K (x i)) (algebraMap K₀ K (x j)) *
        algebraMap K₀ K (value Q (x j) (x i)) =
        algebraMap K₀ K (nodeWeight x i * nodeWeight x j * (x i - x j) * value Q (x j) (x i)) *
          value P (algebraMap K₀ K (x i)) (algebraMap K₀ K (x j)) := by
      simp only [map_mul, map_sub]; ring
    rw [h, coord_value]; ring
  · exact map_zero l

/-- The radical over the larger field is spanned by the radical over the smaller field. -/
theorem finrank_radical_le (x : ι → K₀) (L : ι → ι → Prop) (m n : ℕ) :
    finrank K (radical (fun i => algebraMap K₀ K (x i)) L m n) ≤ finrank K₀ (radical x L m n) := by
  let b := Module.Basis.ofVectorSpace K₀ K
  let r := finBasis K₀ (radical x L m n)
  let v : Fin (finrank K₀ (radical x L m n)) → (Fin m → Fin n → K) := fun j a b => algebraMap K₀ K ((r j).val a b)
  have h1 : radical (fun i => algebraMap K₀ K (x i)) L m n ≤ Submodule.span K (Set.range v) := by
    intro P hP
    -- the coordinates of `P`
    let Pc : Module.Basis.ofVectorSpaceIndex K₀ K → Fin m → Fin n → K₀ := fun i a c => b.repr (P a c) i
    have h2 : ∀ i, Pc i ∈ radical x L m n := by
      intro i Q
      have h3 := coord_localForm ((Finsupp.lapply i).comp b.repr.toLinearMap) x L P Q
      rw [hP, map_zero] at h3
      exact h3.symm
    let s : Finset (Module.Basis.ofVectorSpaceIndex K₀ K) := univ.biUnion fun a => univ.biUnion fun c => (b.repr (P a c)).support
    have h3 : P = ∑ i ∈ s, b i • fun a c => algebraMap K₀ K (Pc i a c) := by
      funext a c
      rw [Finset.sum_apply, Finset.sum_apply]
      have h4 := b.linearCombination_repr (P a c)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (P a c)) (s := s) (by
        intro i hi
        exact mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨c, mem_univ _, hi⟩⟩) (fun i r => r • b i)
        (fun i _ => zero_smul _ _)] at h4
      refine h4.symm.trans (sum_congr rfl fun i _ => ?_)
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [h3]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h5 := r.sum_repr ⟨Pc i, h2 i⟩
    have h6 : (fun a c => algebraMap K₀ K (Pc i a c)) = ∑ j, algebraMap K₀ K (r.repr ⟨Pc i, h2 i⟩ j) • v j := by
      funext a c
      have h7 := congrFun (congrFun (congrArg Subtype.val h5) a) c
      rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply] at h7
      change _ = Pc i a c at h7
      rw [← h7, map_sum, Finset.sum_apply, Finset.sum_apply]
      apply sum_congr rfl; intro j _
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, v]
    rw [h6]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h8 : finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card (Fin (finrank K₀ (radical x L m n))) :=
    finrank_range_le_card v
  have h9 : FiniteDimensional K (Submodule.span K (Set.range v)) := FiniteDimensional.span_of_finite K (Set.finite_range v)
  rw [Fintype.card_fin] at h8
  exact (Submodule.finrank_mono h1).trans h8

end Algebra

/-- Names of the variables do not matter. -/
theorem finrank_radical_var {V : Type} (j : ι → V) (hj : Function.Injective j) (L : ι → ι → Prop) (m n : ℕ) :
    finrank (RatFun V) (radical (fun i => (var (j i) : RatFun V)) L m n) ≤
      finrank (RatFun ι) (radical (var : ι → RatFun ι) L m n) := by
  let g : MvPolynomial ι (ZMod 2) →+* RatFun V :=
    (algebraMap (MvPolynomial V (ZMod 2)) (RatFun V)).comp (MvPolynomial.rename j).toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (MvPolynomial V (ZMod 2)) (RatFun V)).comp (MvPolynomial.rename_injective j hj)
  let φ : RatFun ι →+* RatFun V := IsFractionRing.lift hg
  let := φ.toAlgebra
  have h : (fun i => (var (j i) : RatFun V)) = fun i => algebraMap (RatFun ι) (RatFun V) (var i) := by
    funext i
    change _ = φ (var i)
    rw [var, var, IsFractionRing.lift_algebraMap]
    change _ = algebraMap (MvPolynomial V (ZMod 2)) (RatFun V) (MvPolynomial.rename j (MvPolynomial.X i))
    rw [MvPolynomial.rename_X]
  rw [h]
  exact finrank_radical_le var L m n

end OddCrossing
