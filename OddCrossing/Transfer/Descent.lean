import OddCrossing.Transfer.Stress

/-! The local equations at a vertex, and the division by a linear factor. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

variable {A B E K : Type*} [Fintype E] [Field K]

namespace Frame

variable {F : Frame A B E K}

theorem stress_cycle {z : E → K} (hz : z ∈ F.stress K) {d : ℕ} (hd : d ≤ F.q) :
    (∀ i, ∑ g with F.a g = i, F.y g ^ d * z g = 0) ∧ ∀ j, ∑ g with F.b g = j, F.y g ^ d * z g = 0 := by
  refine ⟨fun i => hz.1 i d hd, fun j => ?_⟩
  have h := hz.2 j 0 (Nat.zero_le _)
  have h1 : ∀ g ∈ univ.filter fun g => F.b g = j, F.y g ^ d * z g = F.s j ^ d * (F.x g ^ 0 • z g) := by
    intro g hg
    rw [mem_filter] at hg
    rw [y, hg.2, pow_zero, one_smul]
  rw [sum_congr rfl h1, ← mul_sum, h, mul_zero]

/-- The pairing of an edge with a stress. -/
theorem pot_stress (hF : F.Valid) {z : E → K} (hz : z ∈ F.stress K) {d : ℕ} (hd : d ≤ F.q) (f : E) :
    ∑ g, F.J f g * (F.y g ^ d * z g) = F.om (F.wA (F.a f)) 0 d z + F.om (F.wB (F.b f)) 0 d z := by
  obtain ⟨h1, h2⟩ := stress_cycle hz hd
  rw [hF.pot _ h1 h2 f, om_apply, om_apply]
  congr 1 <;> (apply sum_congr rfl; intro g _; rw [smul_eq_mul]; ring)

/-- The potential at a vertex of `A`, corrected by the family `W`. -/
def RA (F : Frame A B E K) (z : E → K[X][X]) (W : ℕ → ℕ → K[X][X]) (i : A) (c d : ℕ) : K[X] :=
  F.om (F.wA i) c d (fun g => atA (F.t i) (z g)) - atA (F.t i) (W c d)

/-- The potential at a vertex of `B`, corrected by the family `W`. -/
def RB (F : Frame A B E K) (z : E → K[X][X]) (W : ℕ → ℕ → K[X][X]) (j : B) (c d : ℕ) : K[X] :=
  F.om (F.wB j) c d (fun g => atB (F.s j) (z g)) + atB (F.s j) (W c d)

section Corrected

variable {k : ℕ} {z : E → K[X][X]} {W : ℕ → ℕ → K[X][X]} (h1 : ∀ g, z g ∈ Bi K k F.q)
  (h4 : ∀ c d, W c d ∈ Bi K F.p F.q) (h5 : F.Trivial z W)
include h1 h4 h5

omit h5 in
theorem RA_low (i : A) (c d : ℕ) : Low F.q (F.RA z W i c d) :=
  (om_low _ _ _ fun g => atA_low (h1 g) _).sub (atA_low (h4 c d) _)

omit h5 in
theorem RB_low (hk : k ≤ F.p) (j : B) (c d : ℕ) : Low F.p (F.RB z W j c d) :=
  (om_low _ _ _ fun g => (atB_low (h1 g) _).mono hk).add (atB_low (h4 c d) _)

theorem RA_shift (i : A) : ∀ c < F.p, ∀ d ≤ F.q, F.RA z W i (c + 1) d = C (F.t i) * F.RA z W i c d := by
  intro c hc d hd
  refine sub_eq_zero.mp (shift_zero (fun d => F.RA z W i (c + 1) d - C (F.t i) * F.RA z W i c d) ?_ ?_ d hd)
  · intro d hd
    have h := h5.1 i c hc d hd
    rw [motA_apply] at h
    simp only [ex, map_add, map_sub, map_mul, atA_X, atA_CX] at h
    simp only [RA]
    linear_combination h
  · exact (RA_low h1 h4 i _ _).sub ((RA_low h1 h4 i _ _).C_mul _)

theorem RB_shift (hk : k ≤ F.p) (j : B) :
    ∀ c ≤ F.p, ∀ d < F.q, F.RB z W j c (d + 1) = C (F.s j) * F.RB z W j c d := by
  intro c hc d hd
  refine sub_eq_zero.mp (shift_zero (fun c => F.RB z W j c (d + 1) - C (F.s j) * F.RB z W j c d) ?_ ?_ c hc)
  · intro c hc
    have h := h5.2 j c hc d hd
    rw [motB_apply] at h
    simp only [ex, map_add, map_sub, map_mul, atB_X, atB_CX] at h
    simp only [RB]
    linear_combination h
  · exact (RB_low h1 h4 hk j _ _).sub ((RB_low h1 h4 hk j _ _).C_mul _)

/-- The local equations: only the edges at one vertex of `A` appear. -/
theorem local_equation (hF : F.Valid) (hk : k ≤ F.p) (h2 : z ∈ F.stress K[X][X])
    (h3 : ∀ f g, F.a f ≠ F.a g → F.b f ≠ F.b g → F.J f g ≠ 0 → at2 (F.x f) (F.y f) (z g) = 0) (f : E) :
    ∀ d < F.q, (F.RA z W (F.a f) 0 (d + 1)).eval (F.y f) - F.y f * (F.RA z W (F.a f) 0 d).eval (F.y f) =
      ∑ g with F.a g = F.a f, F.J f g * (F.y g - F.y f) * F.y g ^ d * (atA (F.t (F.a f)) (z g)).eval (F.y f) := by
  intro d hd
  -- the stress that belongs to the edge `f`
  let v : E → K := fun g => at2 (F.x f) (F.y f) (z g)
  have hv : v ∈ F.stress K := stress_map (at2 (F.x f) (F.y f)).toLinearMap h2
  have hA : ∀ d, (F.RA z W (F.a f) 0 d).eval (F.y f) =
      F.om (F.wA (F.a f)) 0 d v - at2 (F.x f) (F.y f) (W 0 d) := by
    intro d
    rw [RA, eval_sub, eval_atA]
    congr 1
    have := om_map (F := F) (aeval (R := K) (F.y f)).toLinearMap (F.wA (F.a f)) 0 d
      fun g => atA (F.t (F.a f)) (z g)
    simp only [AlgHom.toLinearMap_apply, coe_aeval_eq_eval, eval_atA] at this
    exact this
  have hB : ∀ d, (F.RB z W (F.b f) 0 d).eval (F.x f) =
      F.om (F.wB (F.b f)) 0 d v + at2 (F.x f) (F.y f) (W 0 d) := by
    intro d
    rw [RB, eval_add, eval_atB]
    congr 1
    have := om_map (F := F) (aeval (R := K) (F.x f)).toLinearMap (F.wB (F.b f)) 0 d
      fun g => atB (F.s (F.b f)) (z g)
    simp only [AlgHom.toLinearMap_apply, coe_aeval_eq_eval, eval_atB] at this
    exact this
  have hN : ∀ d ≤ F.q, ∑ g, F.J f g * (F.y g ^ d * v g) =
      (F.RA z W (F.a f) 0 d).eval (F.y f) + (F.RB z W (F.b f) 0 d).eval (F.x f) := by
    intro d hd
    rw [pot_stress hF hv hd f, hA, hB]; ring
  have hR := congrArg (eval (F.x f)) (RB_shift h1 h4 h5 hk (F.b f) 0 (Nat.zero_le _) d hd)
  rw [eval_mul, eval_C] at hR
  have h6 : (F.RA z W (F.a f) 0 (d + 1)).eval (F.y f) - F.y f * (F.RA z W (F.a f) 0 d).eval (F.y f) =
      ∑ g, F.J f g * (F.y g - F.y f) * F.y g ^ d * v g := by
    have h7 := hN (d + 1) hd
    have h8 := hN d hd.le
    have h9 : ∑ g, F.J f g * (F.y g - F.y f) * F.y g ^ d * v g =
        ∑ g, F.J f g * (F.y g ^ (d + 1) * v g) - F.y f * ∑ g, F.J f g * (F.y g ^ d * v g) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro g _; ring
    rw [h9, h7, h8, hR]
    simp only [y]; ring
  rw [h6, sum_filter]
  apply sum_congr rfl; intro g _
  split_ifs with ha
  · rw [eval_atA]; rfl
  · by_cases hb : F.b f = F.b g
    · rw [show F.y g = F.y f by rw [y, y, hb]]; ring
    · by_cases hJ : F.J f g = 0
      · rw [hJ]; ring
      · rw [show v g = 0 from h3 f g (fun h => ha h.symm) hb hJ]; ring

end Corrected

/-- The solutions of the local equations at a vertex `i` of `A`. -/
def loc (F : Frame A B E K) (i : A) : Submodule K (E → K[X]) where
  carrier := {Z | (∀ g, F.a g ≠ i → Z g = 0) ∧ (∀ g, Low F.q (Z g)) ∧
    (∀ c ≤ F.q, ∑ g with F.a g = i, F.y g ^ c • Z g = 0) ∧
    ∃ r : ℕ → K[X], (∀ d, Low F.q (r d)) ∧ ∀ f, F.a f = i → ∀ d < F.q,
      (r (d + 1)).eval (F.y f) - F.y f * (r d).eval (F.y f) =
        ∑ g with F.a g = i, F.J f g * (F.y g - F.y f) * F.y g ^ d * (Z g).eval (F.y f)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => Low.zero _, by simp, 0, fun _ => Low.zero _, by simp⟩
  add_mem' := by
    rintro Z Z' ⟨h1, h2, h3, r, h4, h5⟩ ⟨h1', h2', h3', r', h4', h5'⟩
    refine ⟨fun g hg => by rw [Pi.add_apply, h1 g hg, h1' g hg, add_zero], fun g => (h2 g).add (h2' g),
      fun c hc => ?_, r + r', fun d => (h4 d).add (h4' d), fun f hf d hd => ?_⟩
    · simp only [Pi.add_apply, smul_add, sum_add_distrib]; rw [h3 c hc, h3' c hc, add_zero]
    · simp only [Pi.add_apply, eval_add, mul_add, sum_add_distrib]
      rw [← h5 f hf d hd, ← h5' f hf d hd]; ring
  smul_mem' := by
    rintro c Z ⟨h1, h2, h3, r, h4, h5⟩
    refine ⟨fun g hg => by rw [Pi.smul_apply, h1 g hg, smul_zero], fun g => (h2 g).smul c,
      fun e he => ?_, c • r, fun d => (h4 d).smul c, fun f hf d hd => ?_⟩
    · simp only [Pi.smul_apply, smul_comm _ c, ← smul_sum]; rw [h3 e he, smul_zero]
    · simp only [Pi.smul_apply, eval_smul, smul_eq_mul]
      have := congrArg (c * ·) (h5 f hf d hd)
      simp only [mul_sum] at this
      rw [mul_sub] at this
      have h6 : ∀ g, F.J f g * (F.y g - F.y f) * F.y g ^ d * (c * eval (F.y f) (Z g)) =
          c * (F.J f g * (F.y g - F.y f) * F.y g ^ d * eval (F.y f) (Z g)) := fun g => by ring
      simp only [h6]
      rw [← this]; ring

/-- The restriction of a family to the edges at `i`, with the number of `i` for the first variable. -/
def restr (F : Frame A B E K) (i : A) : (E → K[X][X]) →ₗ[K] (E → K[X]) where
  toFun z g := if F.a g = i then atA (F.t i) (z g) else 0
  map_add' z z' := by funext g; simp only [Pi.add_apply, map_add]; split_ifs <;> simp
  map_smul' c z := by funext g; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype E] in
theorem restr_apply (i : A) (z : E → K[X][X]) (g : E) :
    F.restr i z g = if F.a g = i then atA (F.t i) (z g) else 0 := rfl

theorem restr_mem (hF : F.Valid) {k : ℕ} (hk : k ≤ F.p) {z : E → K[X][X]} (hz : z ∈ F.kern k) (i : A) :
    F.restr i z ∈ F.loc i := by
  obtain ⟨h1, h2, h3, W, h4, h5⟩ := hz
  have h6 : ∀ g ∈ univ.filter fun g => F.a g = i, F.restr i z g = atA (F.t i) (z g) := fun g hg => by
    rw [restr_apply, ite_eq_left (mem_filter.mp hg).2]
  refine ⟨fun g hg => by rw [restr_apply, ite_eq_right hg], fun g => ?_, fun c hc => ?_,
    fun d => F.RA z W i 0 d, fun d => RA_low h1 h4 i 0 d, fun f hf d hd => ?_⟩
  · rw [restr_apply]; split_ifs
    · exact atA_low (h1 g) _
    · exact Low.zero _
  · rw [sum_congr rfl fun g hg => by rw [h6 g hg]]
    exact (stress_map (atA (F.t i)).toLinearMap h2).1 i c hc
  · subst hf
    rw [local_equation h1 h4 h5 hF hk h2 h3 f d hd]
    exact sum_congr rfl fun g hg => by rw [h6 g hg]

/-- Division by `X - x` lowers the degree in the first variable and keeps the degree in the second one. -/
theorem _root_.OddCrossing.Bi_div {k q : ℕ} {P Q : K[X][X]} {x : K} (hP : P ∈ Bi K (k + 1) q)
    (h : P = (X - C (C x)) * Q) : Q ∈ Bi K k q := by
  have h1 : ∀ m, Q.coeff m = P.coeff (m + 1) + C x * Q.coeff (m + 1) := by
    intro m
    rw [h, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; ring
  have h2 : ∀ N m, Q.natDegree < m + N → Low q (Q.coeff m) ∧ (k ≤ m → Q.coeff m = 0) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact ⟨Low.zero q, fun _ => rfl⟩
    | succ N ih =>
      intro m hm
      obtain ⟨h3, h4⟩ := ih (m + 1) (by omega)
      rw [h1 m]
      refine ⟨(hP.2 _).add (h3.C_mul x), fun hk => ?_⟩
      rw [hP.1 (m + 1) (by omega), h4 (by omega)]; simp
  have h3 : ∀ m, _ := fun m => h2 (Q.natDegree + 1) m (by omega)
  exact ⟨fun m hm => (h3 m).2 hm, fun m => (h3 m).1⟩

/-- A family in the kernel that vanishes at all vertices of `A` is divisible, and the quotient is again in the
kernel. -/
theorem descent (hF : F.Valid) {k : ℕ} (hk : k + 1 ≤ F.p) {z : E → K[X][X]} (hz : z ∈ F.kern (k + 1))
    (hdeg : ∀ i, F.q + 1 ≤ (univ.filter fun g => F.a g = i).card) (h0 : ∀ i, F.restr i z = 0) :
    ∃ z' ∈ F.kern k, ∀ g, z g = (X - C (C (F.x g))) * z' g := by
  obtain ⟨h1, h2, h3, W, h4, h5⟩ := hz
  have hz0 : ∀ g, atA (F.x g) (z g) = 0 := by
    intro g
    have := congrFun (h0 (F.a g)) g
    rwa [restr_apply, ite_eq_left rfl] at this
  -- the potentials at the vertices of `A` are given by `W`
  have hRA0 : ∀ i, ∀ d ≤ F.q, F.RA z W i 0 d = 0 := by
    intro i
    apply shift_zero (fun d => F.RA z W i 0 d) _ (RA_low h1 h4 i 0 _)
    intro d hd
    rw [← sub_eq_zero]
    apply Low.eq_zero_of_roots (n := F.q + 1) (((RA_low h1 h4 i 0 _).mono (Nat.le_succ _)).sub (RA_low h1 h4 i 0 _).X_mul)
      ((univ.filter fun g => F.a g = i).image F.y)
    · rw [card_image_of_injOn]
      · exact hdeg i
      · intro f hf g hg hfg
        rw [mem_coe, mem_filter] at hf hg
        exact hF.inj f g (hf.2.trans hg.2.symm) (hF.s_inj hfg)
    · intro u hu
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
      obtain rfl := (mem_filter.mp hf).2
      have h6 := local_equation h1 h4 h5 hF hk h2 h3 f d hd
      rw [eval_sub, eval_mul, eval_X, h6]
      apply sum_eq_zero; intro g hg
      have h7 := hz0 g
      rw [x, (mem_filter.mp hg).2] at h7
      rw [h7]; simp
  have hRA : ∀ i, ∀ c ≤ F.p, ∀ d ≤ F.q, F.RA z W i c d = 0 := by
    intro i c
    induction c with
    | zero => intro _ d hd; exact hRA0 i d hd
    | succ c ih => intro hc d hd; rw [RA_shift h1 h4 h5 i c hc d hd, ih (by omega) d hd, mul_zero]
  -- the quotient
  let z' : E → K[X][X] := fun g => z g /ₘ (X - C (C (F.x g)))
  have hz' : ∀ g, z g = (X - C (C (F.x g))) * z' g := by
    intro g
    refine (mul_divByMonic_eq_iff_isRoot.mpr ?_).symm
    rw [IsRoot, ← atA_apply]; exact hz0 g
  have h1' : ∀ g, z' g ∈ Bi K k F.q := fun g => Bi_div (h1 g) (hz' g)
  have hW : ∀ d, ∃ w : ℕ → K[X][X], (∀ c, Low F.p (w c)) ∧ (∀ c m, Low F.q ((w c).coeff m)) ∧
      ∀ c < F.p, X * w c - w (c + 1) = W c d := by
    intro d
    exact exists_exchange F.p (fun c => W c d) (fun c => (h4 c d).1)
      { carrier := {P | Low F.q P}
        zero_mem' := Low.zero _
        add_mem' := fun h h' => h.add h'
        neg_mem' := fun h => h.neg } (fun c m => (h4 c d).2 m)
  choose w hw1 hw2 hw3 using hW
  refine ⟨z', ⟨h1', ⟨fun i c hc => ?_, fun j c hc => ?_⟩, fun f g ha hb hJ => ?_, fun c d => w d c,
    fun c d => ⟨hw1 d c, hw2 d c⟩, fun i c hc d hd => ?_, fun j c hc d hd => ?_⟩, hz'⟩
  · -- the moments at `A`
    have h6 := h2.1 i c hc
    have h7 : ∑ g with F.a g = i, F.y g ^ c • z g =
        (X - C (C (F.t i))) * ∑ g with F.a g = i, F.y g ^ c • z' g := by
      rw [mul_sum]
      apply sum_congr rfl; intro g hg
      rw [hz' g, x, (mem_filter.mp hg).2, mul_smul_comm]
    rw [h7] at h6
    exact (mul_eq_zero.mp h6).resolve_left (X_sub_C_ne_zero _)
  · -- the moments at `B`
    refine shift_zero (fun c => ∑ g with F.b g = j, F.x g ^ c • z' g) ?_ ?_ c hc
    · intro c hc
      have h6 := h2.2 j c hc.le
      have h7 : ∑ g with F.b g = j, F.x g ^ c • z g = X * ∑ g with F.b g = j, F.x g ^ c • z' g -
          ∑ g with F.b g = j, F.x g ^ (c + 1) • z' g := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro g _
        rw [hz' g, sub_mul, smul_sub, mul_smul_comm, pow_succ, mul_smul]
        congr 2
        rw [← smul_eq_C_mul, ← algebraMap_smul K[X] (F.x g) (z' g)]; rfl
      rw [h7] at h6
      exact (sub_eq_zero.mp h6).symm
    · exact Low.sum _ fun g _ => (((h1' g).1).mono (by omega)).smul _
  · -- the values at the pairs of edges
    have h6 := h3 f g ha hb hJ
    rw [hz' g, map_mul, ← eval_atA, map_sub, atA_X] at h6
    have h7 : atA (F.x f) (C (C (F.x g))) = C (F.x g) := by rw [atA_apply, eval_C]
    rw [h7, eval_sub, eval_C, eval_C] at h6
    exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr fun h => ha (hF.t_inj h))
  · -- the motions at `A`
    have h6 : ∀ c d, F.om (F.wA i) c d (fun g => atA (F.t i) (z g)) =
        C (F.t i) * F.om (F.wA i) c d (fun g => atA (F.t i) (z' g)) -
          F.om (F.wA i) (c + 1) d (fun g => atA (F.t i) (z' g)) := by
      intro c d
      simp only [om_apply]
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro g _
      rw [hz' g, map_mul, map_sub, atA_X, atA_apply (F.t i) (C (C (F.x g))), eval_C]
      simp only [smul_eq_C_mul, C_mul, C_pow, pow_succ]; ring
    have h7 := hRA i c hc.le (d + 1) hd
    have h8 := hRA i c hc.le d hd.le
    unfold RA at h7 h8
    rw [h6] at h7 h8
    have h9 := congrArg (atA (F.t i)) (hw3 (d + 1) c hc)
    have h10 := congrArg (atA (F.t i)) (hw3 d c hc)
    simp only [map_sub, map_mul, atA_X] at h9 h10
    rw [motA_apply]
    simp only [ex, map_add, map_sub, map_mul, atA_X, atA_CX]
    linear_combination -h7 + X * h8 + h9 - X * h10
  · -- the motions at `B`
    have h6 : ∀ c d, F.om (F.wB j) c d (fun g => atB (F.s j) (z g)) =
        X * F.om (F.wB j) c d (fun g => atB (F.s j) (z' g)) -
          F.om (F.wB j) (c + 1) d (fun g => atB (F.s j) (z' g)) := by
      intro c d
      simp only [om_apply]
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro g _
      have h7 : atB (F.s j) (C (C (F.x g))) = C (F.x g) := by simp [atB]
      rw [hz' g, map_mul, map_sub, atB_X, h7]
      simp only [smul_eq_C_mul, C_mul, C_pow, pow_succ]; ring
    have h7 := RB_shift h1 h4 h5 hk j c hc.le d hd
    unfold RB at h7
    rw [h6, h6] at h7
    have h9 := congrArg (atB (F.s j)) (hw3 (d + 1) c hc)
    have h10 := congrArg (atB (F.s j)) (hw3 d c hc)
    simp only [map_sub, map_mul, atB_X] at h9 h10
    rw [motB_apply]
    simp only [ex, map_add, map_sub, map_mul, atB_X, atB_CX]
    linear_combination -h7 - h9 + C (F.s j) * h10

end Frame

end OddCrossing
