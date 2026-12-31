import OddCrossing.Transfer.Isotropic

/-! The number of pairs of edges with an intersection, in terms of the local solution spaces at one class. -/

set_option linter.unusedSectionVars false

noncomputable section
open Polynomial Finset Module
open scoped Classical BigOperators

namespace OddCrossing

/-- Dimension count for a linear map with a distinguished subspace. -/
theorem finrank_add_le {K Z N : Type*} [Field K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [AddCommGroup N]
    [Module K N] [FiniteDimensional K N] (θ : Z →ₗ[K] N) (T : Submodule K N) :
    finrank K Z + finrank K T ≤ finrank K (T.comap θ) + finrank K N := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.mkQ.comp θ)
  have h2 : LinearMap.ker (T.mkQ.comp θ) = T.comap θ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 := Submodule.finrank_le (LinearMap.range (T.mkQ.comp θ))
  have h4 := Submodule.finrank_quotient_add_finrank T
  rw [h2] at h1
  omega

variable {A B E K : Type*} [Fintype E] [Field K] [Fintype A] [Fintype B]

namespace Frame

variable (F : Frame A B E K)

/-- The relations between the conditions for a stress. -/
def rel : Submodule K (A × Fin (F.q + 1) ⊕ B × Fin (F.p + 1) → K) := LinearMap.ker F.mom.transpose.mulVecLin

theorem finrank_lam : Fintype.card E + finrank K F.rel =
    finrank K F.lam + ((F.q + 1) * Fintype.card A + (F.p + 1) * Fintype.card B) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker F.mom.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker F.mom.transpose.mulVecLin
  have h3 : finrank K (LinearMap.range F.mom.transpose.mulVecLin) = finrank K (LinearMap.range F.mom.mulVecLin) :=
    Matrix.rank_transpose F.mom
  rw [finrank_fintype_fun_eq_card] at h1 h2
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  unfold rel lam
  rw [h3] at h2
  rw [mul_comm (F.q + 1), mul_comm (F.p + 1)]
  omega

variable {F}

theorem mem_rel {n : A × Fin (F.q + 1) ⊕ B × Fin (F.p + 1) → K} {P : A → K[X]} {Q : B → K[X]}
    (hP : ∀ i, Low (F.q + 1) (P i)) (hQ : ∀ j, Low (F.p + 1) (Q j)) (h1 : ∀ i c, n (.inl (i, c)) = (P i).coeff c)
    (h2 : ∀ j c, n (.inr (j, c)) = (Q j).coeff c)
    (h : ∀ g, (P (F.a g)).eval (F.y g) + (Q (F.b g)).eval (F.x g) = 0) : n ∈ F.rel := by
  rw [rel, LinearMap.mem_ker]
  funext g
  change ∑ i, F.mom i g * n i = 0
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← h g, (hP _).eval_eq, (hQ _).eval_eq]
  congr 1
  · rw [sum_eq_single (F.a g)]
    · apply sum_congr rfl; intro c _
      simp only [mom, h1, ite_true]; ring
    · intro i _ hi
      apply sum_eq_zero; intro c _
      simp only [mom, ite_eq_right (Ne.symm hi), zero_mul]
    · intro h'; exact absurd (mem_univ _) h'
  · rw [sum_eq_single (F.b g)]
    · apply sum_congr rfl; intro c _
      simp only [mom, h2, ite_true]; ring
    · intro i _ hi
      apply sum_eq_zero; intro c _
      simp only [mom, ite_eq_right (Ne.symm hi), zero_mul]
    · intro h'; exact absurd (mem_univ _) h'

theorem motA_low (z : F.Fam) (i : A) (c d : ℕ) : Low (F.q + 1) (F.motA i c d (F.fam z)) := by
  have h : ∀ c d, Low F.q (F.om (F.wA i) c d fun g => atA (F.t i) (F.fam z g)) := fun c d =>
    om_low _ _ _ fun g => atA_low (fam_mem z g) _
  rw [motA_apply]
  exact (((((h _ _).mono (Nat.le_succ _)).sub (h _ _).X_mul).sub (((h _ _).C_mul _).mono (Nat.le_succ _))).add
    ((h _ _).X_mul.C_mul _))

theorem motB_low (z : F.Fam) (j : B) (c d : ℕ) : Low (F.p + 1) (F.motB j c d (F.fam z)) := by
  have h : ∀ c d, Low F.p (F.om (F.wB j) c d fun g => atB (F.s j) (F.fam z g)) := fun c d =>
    om_low _ _ _ fun g => atB_low (fam_mem z g) _
  rw [motB_apply]
  exact (((((h _ _).mono (Nat.le_succ _)).sub (((h _ _).C_mul _).mono (Nat.le_succ _))).sub (h _ _).X_mul).add
    ((h _ _).C_mul _).X_mul)

/-- The motion of a family with value zero at all pairs of edges satisfies the relations. -/
theorem motion_edge (hF : F.Valid) {z : F.Fam} (hz : F.ev z = 0) {c d : ℕ} (hc : c < F.p) (hd : d < F.q) (f : E) :
    (F.motA (F.a f) c d (F.fam z)).eval (F.y f) + (F.motB (F.b f) c d (F.fam z)).eval (F.x f) = 0 := by
  let v : E → K := fun g => at2 (F.x f) (F.y f) (F.fam z g)
  have hv : v ∈ F.stress K := stress_map (at2 (F.x f) (F.y f)).toLinearMap (fam_stress z)
  have hA : ∀ c d, (F.om (F.wA (F.a f)) c d fun g => atA (F.t (F.a f)) (F.fam z g)).eval (F.y f) =
      ∑ g, F.wA (F.a f) g * (F.x g ^ c * F.y g ^ d * v g) := by
    intro c d
    have := om_map (F := F) (aeval (R := K) (F.y f)).toLinearMap (F.wA (F.a f)) c d
      fun g => atA (F.t (F.a f)) (F.fam z g)
    simp only [AlgHom.toLinearMap_apply, coe_aeval_eq_eval, eval_atA] at this
    rw [this, om_apply]
    apply sum_congr rfl; intro g _; rw [smul_eq_mul, mul_assoc]; rfl
  have hB : ∀ c d, (F.om (F.wB (F.b f)) c d fun g => atB (F.s (F.b f)) (F.fam z g)).eval (F.x f) =
      ∑ g, F.wB (F.b f) g * (F.x g ^ c * F.y g ^ d * v g) := by
    intro c d
    have := om_map (F := F) (aeval (R := K) (F.x f)).toLinearMap (F.wB (F.b f)) c d
      fun g => atB (F.s (F.b f)) (F.fam z g)
    simp only [AlgHom.toLinearMap_apply, coe_aeval_eq_eval, eval_atB] at this
    rw [this, om_apply]
    apply sum_congr rfl; intro g _; rw [smul_eq_mul, mul_assoc]; rfl
  -- the pairing with the four cycles
  have hP : ∀ c ≤ F.p, ∀ d ≤ F.q, ∑ g, F.J f g * (F.x g ^ c * F.y g ^ d * v g) =
      ∑ g, F.wA (F.a f) g * (F.x g ^ c * F.y g ^ d * v g) + ∑ g, F.wB (F.b f) g * (F.x g ^ c * F.y g ^ d * v g) :=
    fun c hc d hd => hF.pot _ (stress_cycle' hv hc hd).1 (stress_cycle' hv hc hd).2 f
  have p1 := hP (c + 1) hc (d + 1) hd
  have p2 := hP (c + 1) hc d hd.le
  have p3 := hP c hc.le (d + 1) hd
  have p4 := hP c hc.le d hd.le
  have h0 : ∑ g, F.J f g * (F.x g ^ (c + 1) * F.y g ^ (d + 1) * v g) -
      F.y f * ∑ g, F.J f g * (F.x g ^ (c + 1) * F.y g ^ d * v g) -
      F.x f * ∑ g, F.J f g * (F.x g ^ c * F.y g ^ (d + 1) * v g) +
      F.x f * (F.y f * ∑ g, F.J f g * (F.x g ^ c * F.y g ^ d * v g)) = 0 := by
    simp only [mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero; intro g _
    have h1 : F.J f g * ((F.x g - F.x f) * (F.y g - F.y f) * v g) = 0 := by
      by_cases ha : F.a f = F.a g
      · rw [show F.x g = F.x f by rw [x, x, ha]]; ring
      by_cases hb : F.b f = F.b g
      · rw [show F.y g = F.y f by rw [y, y, hb]]; ring
      by_cases hJ : F.J f g = 0
      · rw [hJ, zero_mul]
      · rw [show v g = 0 from congrFun hz ⟨(f, g), ha, hb, hJ⟩]; ring
    linear_combination F.x g ^ c * F.y g ^ d * h1
  rw [motA_apply, motB_apply]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, hA, hB]
  change _ - _ - F.x f * _ + F.x f * _ + (_ - F.y f * _ - _ + _ * (F.y f * _)) = 0
  linear_combination h0 - p1 + F.y f * p2 + F.x f * p3 - F.x f * F.y f * p4

variable (F) in
/-- The motions of a family with value zero at all pairs of edges. -/
def motions (hF : F.Valid) : LinearMap.ker F.ev →ₗ[K] (Fin F.p → Fin F.q → F.rel) where
  toFun z c d := ⟨fun i => match i with
    | .inl (i, e) => (F.motA i c d (F.fam z.val)).coeff e
    | .inr (j, e) => (F.motB j c d (F.fam z.val)).coeff e,
    mem_rel (fun i => motA_low z.val i c d) (fun j => motB_low z.val j c d) (fun _ _ => rfl) (fun _ _ => rfl)
      (motion_edge hF (LinearMap.mem_ker.mp z.property) c.isLt d.isLt)⟩
  map_add' z z' := by
    funext c d; apply Subtype.ext; funext i
    rcases i with ⟨i, e⟩ | ⟨j, e⟩
    · change (F.motA i c d (F.fam (z.val + z'.val))).coeff e = _
      rw [map_add, map_add, coeff_add]; rfl
    · change (F.motB j c d (F.fam (z.val + z'.val))).coeff e = _
      rw [map_add, map_add, coeff_add]; rfl
  map_smul' r z := by
    funext c d; apply Subtype.ext; funext i
    rcases i with ⟨i, e⟩ | ⟨j, e⟩
    · change (F.motA i c d (F.fam (r • z.val))).coeff e = _
      rw [map_smul, map_smul, coeff_smul]; rfl
    · change (F.motB j c d (F.fam (r • z.val))).coeff e = _
      rw [map_smul, map_smul, coeff_smul]; rfl

variable (F) in
/-- The coefficients of the families `W`. -/
abbrev WFam : Type _ := Fin (F.p + 1) → Fin (F.q + 1) → Fin F.p → Fin F.q → K

/-- The family of polynomials that belongs to the coefficients. -/
def toW (w : F.WFam) (c d : ℕ) : K[X][X] :=
  if h : c < F.p + 1 ∧ d < F.q + 1 then toPoly F.p F.q (w ⟨c, h.1⟩ ⟨d, h.2⟩) else 0

theorem toW_mem (w : F.WFam) (c d : ℕ) : toW w c d ∈ Bi K F.p F.q := by
  unfold toW; split_ifs
  · exact toPoly_mem _
  · exact Submodule.zero_mem _

theorem toW_add (w w' : F.WFam) : toW (w + w') = toW w + toW w' := by
  funext c d
  simp only [toW, Pi.add_apply]
  split_ifs
  · rw [← map_add]
  · rw [add_zero]

theorem toW_smul (r : K) (w : F.WFam) : toW (r • w) = r • toW w := by
  funext c d
  simp only [toW, Pi.smul_apply]
  split_ifs
  · rw [← map_smul]
  · rw [smul_zero]

variable (F) in
/-- The trivial motions. -/
def trivials : F.WFam →ₗ[K] (Fin F.p → Fin F.q → F.rel) where
  toFun w c d := ⟨fun i => match i with
    | .inl (i, e) => (atA (F.t i) (ex (toW w) c d)).coeff e
    | .inr (j, e) => (-atB (F.s j) (ex (toW w) c d)).coeff e,
    mem_rel (fun i => atA_low (ex_mem (toW_mem w) c d) _) (fun j => (atB_low (ex_mem (toW_mem w) c d) _).neg)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun g => by rw [eval_neg, eval_atA, eval_atB]; exact add_neg_cancel _)⟩
  map_add' w w' := by
    funext c d; apply Subtype.ext; funext i
    rcases i with ⟨i, e⟩ | ⟨j, e⟩
    · change (atA (F.t i) (ex (toW (w + w')) c d)).coeff e = _
      rw [toW_add, ex_add, map_add, coeff_add]; rfl
    · change (-atB (F.s j) (ex (toW (w + w')) c d)).coeff e = _
      rw [toW_add, ex_add, map_add, neg_add, coeff_add]; rfl
  map_smul' r w := by
    funext c d; apply Subtype.ext; funext i
    rcases i with ⟨i, e⟩ | ⟨j, e⟩
    · change (atA (F.t i) (ex (toW (r • w)) c d)).coeff e = _
      rw [toW_smul, ex_smul, map_smul, coeff_smul]; rfl
    · change (-atB (F.s j) (ex (toW (r • w)) c d)).coeff e = _
      rw [toW_smul, ex_smul, map_smul, ← smul_neg, coeff_smul]; rfl

theorem low_eq {n : ℕ} {P Q : K[X]} (hP : Low n P) (hQ : Low n Q) (h : ∀ e : Fin n, P.coeff e = Q.coeff e) : P = Q := by
  ext m
  by_cases hm : m < n
  · exact h ⟨m, hm⟩
  · rw [hP m (by omega), hQ m (by omega)]

theorem trivials_injective (hF : F.Valid) (h : F.p < Fintype.card A ∨ F.q < Fintype.card B) :
    Function.Injective F.trivials := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ c < F.p, ∀ d < F.q, ex (toW w) c d = 0 := by
    intro c hc d hd
    have h2 : ∀ i, (F.trivials w ⟨c, hc⟩ ⟨d, hd⟩).val i = 0 := by
      intro i; rw [hw]; rfl
    rcases h with h | h
    · apply eq_zero_of_atA (ex_mem (toW_mem w) c d) (univ.image F.t) (by
        rw [card_image_of_injective _ hF.t_inj, card_univ]; exact h)
      intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      exact low_eq (atA_low (ex_mem (toW_mem w) c d) _) (Low.zero _) fun e => by
        rw [coeff_zero]; exact h2 (.inl (i, e))
    · apply eq_zero_of_atB (ex_mem (toW_mem w) c d) (univ.image F.s) (by
        rw [card_image_of_injective _ hF.s_inj, card_univ]; exact h)
      intro u hu
      obtain ⟨j, -, rfl⟩ := mem_image.mp hu
      rw [← neg_eq_zero]
      exact low_eq (atB_low (ex_mem (toW_mem w) c d) _).neg (Low.zero _) fun e => by
        rw [coeff_zero]; exact h2 (.inr (j, e))
  have h3 := ex_injective (toW_mem w) h1
  funext c d
  have h4 := h3 c (Nat.le_of_lt_succ c.isLt) d (Nat.le_of_lt_succ d.isLt)
  unfold toW at h4
  rw [dite_eq_left ⟨c.isLt, d.isLt⟩] at h4
  exact toPoly_injective _ _ (h4.trans (map_zero _).symm)

/-- The number of ordered pairs of independent edges with an intersection. -/
theorem card_cross (hF : F.Valid) (h : F.p < Fintype.card A ∨ F.q < Fintype.card B)
    (hdeg : ∀ i, F.q + 1 ≤ (univ.filter fun g => F.a g = i).card) :
    2 * ((F.p * F.q : ℤ) * ((Fintype.card E : ℤ) - (F.q + 1) * Fintype.card A - (F.p + 1) * Fintype.card B +
      (F.p + 1) * (F.q + 1)) - F.p * ∑ i, (finrank K (F.loc i) : ℤ)) ≤ Nat.card F.Cross := by
  rw [Nat.card_eq_fintype_card]
  have h1 := finrank_ev hF
  have h2 := LinearMap.finrank_range_add_finrank_ker F.ev
  have h3 := finrank_add_le (Z := LinearMap.ker F.ev) (N := Fin F.p → Fin F.q → F.rel) (F.motions hF)
    (LinearMap.range F.trivials)
  have h4 : finrank K (LinearMap.range F.trivials) = (F.p + 1) * ((F.q + 1) * (F.p * F.q)) := by
    rw [LinearMap.finrank_range_of_inj (trivials_injective hF h)]
    simp only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, finrank_self, mul_one]
  have h5 : finrank K ((LinearMap.range F.trivials).comap (F.motions hF)) ≤ F.p * ∑ i, finrank K (F.loc i) := by
    refine le_trans ?_ (finrank_kern hF hdeg F.p le_rfl)
    let f : (LinearMap.range F.trivials).comap (F.motions hF) →ₗ[K] F.kern F.p :=
      ((F.fam.comp (LinearMap.ker F.ev).subtype).comp (Submodule.subtype _)).codRestrict _ (by
        rintro ⟨z, w, hw⟩
        have h6 : ∀ (c : Fin F.p) (d : Fin F.q) i, (F.trivials w c d).val i = (F.motions hF z c d).val i := by
          intro c d i; rw [hw]
        refine ⟨fun g => fam_mem z.val g, fam_stress z.val, fun f g ha hb hJ =>
          congrFun (LinearMap.mem_ker.mp z.property) ⟨(f, g), ha, hb, hJ⟩, toW w, toW_mem w,
          fun i c hc d hd => ?_, fun j c hc d hd => ?_⟩
        · exact low_eq (motA_low z.val i c d) (atA_low (ex_mem (toW_mem w) c d) _) fun e =>
            (h6 ⟨c, hc⟩ ⟨d, hd⟩ (.inl (i, e))).symm
        · exact low_eq (motB_low z.val j c d) (atB_low (ex_mem (toW_mem w) c d) _).neg fun e =>
            (h6 ⟨c, hc⟩ ⟨d, hd⟩ (.inr (j, e))).symm)
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro z z' hzz
    apply Subtype.ext; apply Subtype.ext
    exact fam_injective (congrArg Subtype.val hzz)
  have h6 : finrank K F.Fam = F.p * (F.q * finrank K F.lam) := by
    simp only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h7 : finrank K (Fin F.p → Fin F.q → F.rel) = F.p * (F.q * finrank K F.rel) := by
    simp only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h8 := F.finrank_lam
  rw [h4, h7] at h3
  rw [h6] at h2
  have h1' : 2 * (finrank K (LinearMap.range F.ev) : ℤ) ≤ Fintype.card F.Cross := by exact_mod_cast h1
  have h2' : (finrank K (LinearMap.range F.ev) : ℤ) + finrank K (LinearMap.ker F.ev) =
      F.p * (F.q * finrank K F.lam) := by exact_mod_cast h2
  have h3' : (finrank K (LinearMap.ker F.ev) : ℤ) + (F.p + 1) * ((F.q + 1) * (F.p * F.q)) ≤
      finrank K ((LinearMap.range F.trivials).comap (F.motions hF)) + F.p * (F.q * finrank K F.rel) := by
    exact_mod_cast h3
  have h5' : (finrank K ((LinearMap.range F.trivials).comap (F.motions hF)) : ℤ) ≤
      F.p * ∑ i, (finrank K (F.loc i) : ℤ) := by exact_mod_cast h5
  have h8' : (Fintype.card E : ℤ) + finrank K F.rel =
      finrank K F.lam + ((F.q + 1) * Fintype.card A + (F.p + 1) * Fintype.card B) := by exact_mod_cast h8
  have h9 : (F.p * F.q : ℤ) * ((Fintype.card E : ℤ) - (F.q + 1) * Fintype.card A - (F.p + 1) * Fintype.card B) =
      F.p * (F.q * finrank K F.lam) - F.p * (F.q * finrank K F.rel) := by
    linear_combination (F.p * F.q : ℤ) * h8'
  linarith

end Frame

end OddCrossing
