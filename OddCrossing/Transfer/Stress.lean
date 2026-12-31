import OddCrossing.Transfer.Bivariate

/-! Stresses of a bipartite graph, potentials, and the families of stresses in the kernel of the evaluation. -/

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace OddCrossing

/-- A bipartite graph with edges `E` between the classes `A` and `B`, numbers at the vertices, an intersection matrix
and potentials. -/
structure Frame (A B E K : Type*) where
  a : E → A
  b : E → B
  t : A → K
  s : B → K
  J : E → E → K
  wA : A → E → K
  wB : B → E → K
  p : ℕ
  q : ℕ

variable {A B E K : Type*} [Fintype E] [Field K]

/-- The conditions for a frame. Nothing is required for edges with a common endpoint. -/
structure Frame.Valid (F : Frame A B E K) : Prop where
  inj : ∀ f g, F.a f = F.a g → F.b f = F.b g → f = g
  t_inj : Function.Injective F.t
  s_inj : Function.Injective F.s
  pot : ∀ z : E → K, (∀ i, ∑ g with F.a g = i, z g = 0) → (∀ j, ∑ g with F.b g = j, z g = 0) →
    ∀ f, ∑ g, F.J f g * z g = ∑ g, F.wA (F.a f) g * z g + ∑ g, F.wB (F.b f) g * z g
  symm : ∀ f g, F.a f ≠ F.a g → F.b f ≠ F.b g → F.J f g = F.J g f

namespace Frame

variable (F : Frame A B E K) {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- The number at the endpoint of an edge in `A`. -/
def x (g : E) : K := F.t (F.a g)

/-- The number at the endpoint of an edge in `B`. -/
def y (g : E) : K := F.s (F.b g)

variable (M) in
/-- The stresses with values in a vector space. -/
def stress : Submodule K (E → M) where
  carrier := {z | (∀ i, ∀ c ≤ F.q, ∑ g with F.a g = i, F.y g ^ c • z g = 0) ∧
    ∀ j, ∀ c ≤ F.p, ∑ g with F.b g = j, F.x g ^ c • z g = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro z z' ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i c hc => ?_, fun j c hc => ?_⟩
    · simp only [Pi.add_apply, smul_add, sum_add_distrib]; rw [h1 i c hc, h3 i c hc, add_zero]
    · simp only [Pi.add_apply, smul_add, sum_add_distrib]; rw [h2 j c hc, h4 j c hc, add_zero]
  smul_mem' := by
    rintro r z ⟨h1, h2⟩
    refine ⟨fun i c hc => ?_, fun j c hc => ?_⟩
    · simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum]; rw [h1 i c hc, smul_zero]
    · simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum]; rw [h2 j c hc, smul_zero]

variable {F}

theorem stress_map (f : M →ₗ[K] M') {z : E → M} (hz : z ∈ F.stress M) : (fun g => f (z g)) ∈ F.stress M' := by
  refine ⟨fun i c hc => ?_, fun j c hc => ?_⟩
  · have := congrArg f (hz.1 i c hc)
    simpa only [map_sum, map_smul, map_zero] using this
  · have := congrArg f (hz.2 j c hc)
    simpa only [map_sum, map_smul, map_zero] using this

variable (F) in
/-- The value of a potential at the product of a chain and a monomial. -/
def om (w : E → K) (c d : ℕ) : (E → M) →ₗ[K] M where
  toFun z := ∑ g, (w g * (F.x g ^ c * F.y g ^ d)) • z g
  map_add' z z' := by simp only [Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' r z := by simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum, RingHom.id_apply]

theorem om_apply (w : E → K) (c d : ℕ) (z : E → M) :
    F.om w c d z = ∑ g, (w g * (F.x g ^ c * F.y g ^ d)) • z g := rfl

theorem om_map (f : M →ₗ[K] M') (w : E → K) (c d : ℕ) (z : E → M) :
    f (F.om w c d z) = F.om w c d fun g => f (z g) := by
  simp only [om_apply, map_sum, map_smul]

theorem om_low {n : ℕ} (w : E → K) (c d : ℕ) {z : E → K[X]} (hz : ∀ g, Low n (z g)) : Low n (F.om w c d z) :=
  Low.sum _ fun g _ => (hz g).smul _

/-- The motion of a family at a vertex of `A`. -/
def motA (F : Frame A B E K) (i : A) (c d : ℕ) : (E → K[X][X]) →ₗ[K] K[X] where
  toFun z :=
    F.om (F.wA i) (c + 1) (d + 1) (fun g => atA (F.t i) (z g)) - X * F.om (F.wA i) (c + 1) d (fun g => atA (F.t i) (z g)) -
      C (F.t i) * F.om (F.wA i) c (d + 1) (fun g => atA (F.t i) (z g)) +
      C (F.t i) * (X * F.om (F.wA i) c d (fun g => atA (F.t i) (z g)))
  map_add' z z' := by
    have h : (fun g => atA (F.t i) ((z + z') g)) = (fun g => atA (F.t i) (z g)) + fun g => atA (F.t i) (z' g) := by
      funext g; simp only [Pi.add_apply, map_add]
    simp only [h, map_add]; ring
  map_smul' r z := by
    have h : (fun g => atA (F.t i) ((r • z) g)) = r • fun g => atA (F.t i) (z g) := by
      funext g; simp only [Pi.smul_apply, map_smul]
    simp only [h, map_smul, mul_smul_comm, RingHom.id_apply, smul_add, smul_sub]

/-- The motion of a family at a vertex of `B`. -/
def motB (F : Frame A B E K) (j : B) (c d : ℕ) : (E → K[X][X]) →ₗ[K] K[X] where
  toFun z :=
    F.om (F.wB j) (c + 1) (d + 1) (fun g => atB (F.s j) (z g)) -
      C (F.s j) * F.om (F.wB j) (c + 1) d (fun g => atB (F.s j) (z g)) -
      X * F.om (F.wB j) c (d + 1) (fun g => atB (F.s j) (z g)) +
      X * (C (F.s j) * F.om (F.wB j) c d (fun g => atB (F.s j) (z g)))
  map_add' z z' := by
    have h : (fun g => atB (F.s j) ((z + z') g)) = (fun g => atB (F.s j) (z g)) + fun g => atB (F.s j) (z' g) := by
      funext g; simp only [Pi.add_apply, map_add]
    simp only [h, map_add]; ring
  map_smul' r z := by
    have h : (fun g => atB (F.s j) ((r • z) g)) = r • fun g => atB (F.s j) (z g) := by
      funext g; simp only [Pi.smul_apply, map_smul]
    simp only [h, map_smul, mul_smul_comm, RingHom.id_apply, smul_add, smul_sub]

theorem motA_apply (i : A) (c d : ℕ) (z : E → K[X][X]) : F.motA i c d z =
    F.om (F.wA i) (c + 1) (d + 1) (fun g => atA (F.t i) (z g)) - X * F.om (F.wA i) (c + 1) d (fun g => atA (F.t i) (z g)) -
      C (F.t i) * F.om (F.wA i) c (d + 1) (fun g => atA (F.t i) (z g)) +
      C (F.t i) * (X * F.om (F.wA i) c d (fun g => atA (F.t i) (z g))) := rfl

theorem motB_apply (j : B) (c d : ℕ) (z : E → K[X][X]) : F.motB j c d z =
    F.om (F.wB j) (c + 1) (d + 1) (fun g => atB (F.s j) (z g)) -
      C (F.s j) * F.om (F.wB j) (c + 1) d (fun g => atB (F.s j) (z g)) -
      X * F.om (F.wB j) c (d + 1) (fun g => atB (F.s j) (z g)) +
      X * (C (F.s j) * F.om (F.wB j) c d (fun g => atB (F.s j) (z g))) := rfl

/-- The motions that come from the family `W`. -/
def Trivial (F : Frame A B E K) (z : E → K[X][X]) (W : ℕ → ℕ → K[X][X]) : Prop :=
  (∀ i, ∀ c < F.p, ∀ d < F.q, F.motA i c d z = atA (F.t i) (ex W c d)) ∧
    ∀ j, ∀ c < F.p, ∀ d < F.q, F.motB j c d z = -atB (F.s j) (ex W c d)

theorem ex_zero (c d : ℕ) : ex (0 : ℕ → ℕ → K[X][X]) c d = 0 := by simp [ex]

theorem ex_add (W W' : ℕ → ℕ → K[X][X]) (c d : ℕ) : ex (W + W') c d = ex W c d + ex W' c d := by
  simp only [ex, Pi.add_apply]; ring

theorem ex_smul (r : K) (W : ℕ → ℕ → K[X][X]) (c d : ℕ) : ex (r • W) c d = r • ex W c d := by
  simp only [ex, Pi.smul_apply, mul_smul_comm, smul_add, smul_sub]

theorem Trivial.zero : F.Trivial 0 0 := by
  refine ⟨fun i c _ d _ => ?_, fun j c _ d _ => ?_⟩
  · rw [(F.motA i c d).map_zero, ex_zero, map_zero (atA (F.t i))]
  · rw [(F.motB j c d).map_zero, ex_zero, map_zero (atB (F.s j)), neg_zero]

theorem Trivial.add {z z' : E → K[X][X]} {W W' : ℕ → ℕ → K[X][X]} (h : F.Trivial z W) (h' : F.Trivial z' W') :
    F.Trivial (z + z') (W + W') := by
  refine ⟨fun i c hc d hd => ?_, fun j c hc d hd => ?_⟩
  · rw [(F.motA i c d).map_add, h.1 i c hc d hd, h'.1 i c hc d hd, ex_add, map_add (atA (F.t i))]
  · rw [(F.motB j c d).map_add, h.2 j c hc d hd, h'.2 j c hc d hd, ex_add, map_add (atB (F.s j)), neg_add]

theorem Trivial.smul {z : E → K[X][X]} {W : ℕ → ℕ → K[X][X]} (r : K) (h : F.Trivial z W) :
    F.Trivial (r • z) (r • W) := by
  refine ⟨fun i c hc d hd => ?_, fun j c hc d hd => ?_⟩
  · rw [(F.motA i c d).map_smul, h.1 i c hc d hd, ex_smul, map_smul]
  · rw [(F.motB j c d).map_smul, h.2 j c hc d hd, ex_smul, map_smul, smul_neg]

/-- The families of stresses of degree less than `k` in the first variable that vanish at all pairs of independent
edges with an intersection and have trivial motions. -/
def kern (F : Frame A B E K) (k : ℕ) : Submodule K (E → K[X][X]) where
  carrier := {z | (∀ g, z g ∈ Bi K k F.q) ∧ z ∈ F.stress K[X][X] ∧
    (∀ f g, F.a f ≠ F.a g → F.b f ≠ F.b g → F.J f g ≠ 0 → at2 (F.x f) (F.y f) (z g) = 0) ∧
    ∃ W : ℕ → ℕ → K[X][X], (∀ c d, W c d ∈ Bi K F.p F.q) ∧ F.Trivial z W}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, Submodule.zero_mem _, fun _ _ _ _ _ => map_zero _,
    0, fun _ _ => Submodule.zero_mem _, Trivial.zero⟩
  add_mem' := by
    rintro z z' ⟨h1, h2, h3, W, h4, h5⟩ ⟨h1', h2', h3', W', h4', h5'⟩
    refine ⟨fun g => Submodule.add_mem _ (h1 g) (h1' g), Submodule.add_mem _ h2 h2', fun f g ha hb hJ => ?_,
      W + W', fun c d => Submodule.add_mem _ (h4 c d) (h4' c d), h5.add h5'⟩
    rw [Pi.add_apply, map_add, h3 f g ha hb hJ, h3' f g ha hb hJ, add_zero]
  smul_mem' := by
    rintro r z ⟨h1, h2, h3, W, h4, h5⟩
    refine ⟨fun g => Submodule.smul_mem _ r (h1 g), Submodule.smul_mem _ r h2, fun f g ha hb hJ => ?_,
      r • W, fun c d => Submodule.smul_mem _ r (h4 c d), h5.smul r⟩
    rw [Pi.smul_apply, map_smul, h3 f g ha hb hJ, smul_zero]

end Frame

end OddCrossing
