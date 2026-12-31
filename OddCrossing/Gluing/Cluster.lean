import OddCrossing.Gluing.Scales
import OddCrossing.Gluing.Shift

/-! A cluster of `i + j` vertices whose numbers come close to each other. The limit of the local form has a part for the vertices without
the cluster, a part for the cluster, and a pairing between the cluster and the other vertices. This file contains the matrix of the
pairing, the exponents of the monomials that are used, and the ranks of matrices with these blocks. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix
open scoped Classical BigOperators

namespace OddCrossing

section Cluster

variable {F R H : Type} [Field F] [Fintype R] [Fintype H]

/-- The pairing between a cluster `H` and the other vertices `R`. The relation `E` tells which arcs go from the cluster to
the other vertices. -/
def crossMatrix {F R H : Type} [Field F] [Fintype R] [Fintype H] (x : R → F) (y : H → F) (E : H → R → Prop) (i k j m : ℕ) :
    Matrix (Fin i × Fin k) (Fin j × Fin m) F :=
  fun s t => ∑ p, ∑ u, if E p u then
    nodeWeight y p * nodeWeight x u * x u * (y p ^ ((s.1 : ℕ) + t.1) * x u ^ ((s.2 : ℕ) + t.2)) else 0

theorem erase_inl {inst : DecidableEq (R ⊕ H)} (u : R) : @Finset.erase _ inst univ (Sum.inl u : R ⊕ H) = (univ.erase u).disjSum univ := by
  ext v; rcases v with v | v <;> simp

theorem erase_inr {inst : DecidableEq (R ⊕ H)} (p : H) : @Finset.erase _ inst univ (Sum.inr p : R ⊕ H) = univ.disjSum (univ.erase p) := by
  ext v; rcases v with v | v <;> simp

/-- The pairs of exponents that are used: the polynomials without the cluster, and the two sides of the pairing. -/
abbrev ClusterIndex (i k j m : ℕ) : Type := (Fin m × Fin k) ⊕ ((Fin i × Fin k) ⊕ (Fin j × Fin m))

section Index

variable {i k j m : ℕ}

/-- The degree in the first variable. -/
def deg1 : ClusterIndex i k j m → ℕ := Sum.elim (fun s => i + s.1) (Sum.elim (fun s => s.1) fun s => i + s.2)

/-- The degree in the second variable. -/
def deg2 : ClusterIndex i k j m → ℕ := Sum.elim (fun s => j + s.2) (Sum.elim (fun s => j + s.2) fun s => s.1)

theorem deg1_lt (s : ClusterIndex i k j m) : deg1 s < m + i := by
  rcases s with s | s | s <;> simp only [deg1, Sum.elim_inl, Sum.elim_inr]
  · have := s.1.isLt; omega
  · have := s.1.isLt; omega
  · have := s.2.isLt; omega

theorem deg2_lt (s : ClusterIndex i k j m) : deg2 s < k + j := by
  rcases s with s | s | s <;> simp only [deg2, Sum.elim_inl, Sum.elim_inr]
  · have := s.2.isLt; omega
  · have := s.2.isLt; omega
  · have := s.1.isLt; omega

end Index

/-- The rank of a matrix with the blocks of the limit. -/
theorem rank_blocks_le {n a b : Type} [Fintype n] [Fintype a] [Fintype b] (A : Matrix n n F) (B : Matrix a b F) {c : F}
    (hc : c ≠ 0) : A.rank + 2 * B.rank ≤
      (fromBlocks A 0 0 (fromBlocks 0 (c • B) (c • Bᵀ) 0) : Matrix (n ⊕ (a ⊕ b)) (n ⊕ (a ⊕ b)) F).rank := by
  set M : Matrix (n ⊕ (a ⊕ b)) (n ⊕ (a ⊕ b)) F := fromBlocks A 0 0 (fromBlocks 0 (c • B) (c • Bᵀ) 0) with hM
  have hker : ∀ v ∈ LinearMap.ker M.mulVecLin, A *ᵥ (v ∘ Sum.inl) = 0 ∧ B *ᵥ (v ∘ Sum.inr ∘ Sum.inr) = 0 ∧
      Bᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inl) = 0 := by
    intro v hv
    have h1 : M *ᵥ v = 0 := hv
    rw [hM, fromBlocks_mulVec, fromBlocks_mulVec] at h1
    refine ⟨?_, ?_, ?_⟩
    · funext s
      have h2 := congrFun h1 (Sum.inl s)
      simpa using h2
    · funext s
      have h2 := congrFun h1 (Sum.inr (Sum.inl s))
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc
    · funext s
      have h2 := congrFun h1 (Sum.inr (Sum.inr s))
      simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add, add_zero, Matrix.smul_mulVec, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc
  let φ : LinearMap.ker M.mulVecLin →ₗ[F]
      (LinearMap.ker A.mulVecLin × (LinearMap.ker B.mulVecLin × LinearMap.ker Bᵀ.mulVecLin)) :=
    { toFun := fun v => (⟨v.val ∘ Sum.inl, (hker v.val v.property).1⟩, ⟨v.val ∘ Sum.inr ∘ Sum.inr, (hker v.val v.property).2.1⟩,
        ⟨v.val ∘ Sum.inr ∘ Sum.inl, (hker v.val v.property).2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext; funext s
    rcases s with s | s | s
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) s
    · exact congrFun (congrArg Subtype.val (congrArg (fun p => p.2.2) h)) s
    · exact congrFun (congrArg Subtype.val (congrArg (fun p => p.2.1) h)) s
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [finrank_prod, finrank_prod] at h1
  have h2 := M.mulVecLin.finrank_range_add_finrank_ker
  have h3 := A.mulVecLin.finrank_range_add_finrank_ker
  have h4 := B.mulVecLin.finrank_range_add_finrank_ker
  have h5 := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  have h6 := B.rank_transpose
  rw [finrank_pi] at h2 h3 h4 h5
  rw [Fintype.card_sum, Fintype.card_sum] at h2
  unfold Matrix.rank at h6 ⊢
  omega

/-- The rank of a matrix with two blocks. -/
theorem rank_add_blocks {a b : Type} [Fintype a] [Fintype b] (A : Matrix a a F) (B : Matrix b b F) :
    A.rank + B.rank ≤ (fromBlocks A 0 0 B).rank := by
  set M : Matrix (a ⊕ b) (a ⊕ b) F := fromBlocks A 0 0 B with hM
  have hker : ∀ v ∈ LinearMap.ker M.mulVecLin, A *ᵥ (v ∘ Sum.inl) = 0 ∧ B *ᵥ (v ∘ Sum.inr) = 0 := by
    intro v hv
    have h1 : M *ᵥ v = 0 := hv
    rw [hM, fromBlocks_mulVec] at h1
    refine ⟨?_, ?_⟩
    · funext i
      have h2 := congrFun h1 (Sum.inl i)
      simpa using h2
    · funext i
      have h2 := congrFun h1 (Sum.inr i)
      simpa using h2
  let φ : LinearMap.ker M.mulVecLin →ₗ[F] (LinearMap.ker A.mulVecLin × LinearMap.ker B.mulVecLin) :=
    { toFun := fun v => (⟨v.val ∘ Sum.inl, (hker v.val v.property).1⟩, ⟨v.val ∘ Sum.inr, (hker v.val v.property).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext; funext i
    rcases i with i | i
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) i
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) i
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [finrank_prod] at h1
  have h2 := M.mulVecLin.finrank_range_add_finrank_ker
  have h3 := A.mulVecLin.finrank_range_add_finrank_ker
  have h4 := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h2 h3 h4
  rw [Fintype.card_sum] at h2
  unfold Matrix.rank
  omega

end Cluster

end OddCrossing
