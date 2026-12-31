import OddCrossing.Gluing.Parts
import OddCrossing.Form.Detectors

/-! **Halvings of a tournament.** If every tournament has a division into two halves such that the pairing between the halves has a small
defect, then a bound for the radicals gives a bound for the radicals for twice the degrees. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Halvings

/-- The radicals for the degrees less than `m` and less than `k` have at most the dimension `B`, for all tournaments with
`m + k + 1` vertices. -/
def RadicalBound (m k : ℕ) (B : ℝ) : Prop :=
  ∀ L : Fin (m + k + 1) → Fin (m + k + 1) → Prop, IsTournament L →
    (finrank (RatFun (Fin (m + k + 1))) (radical (var : Fin (m + k + 1) → RatFun (Fin (m + k + 1))) L m k) : ℝ) ≤ B

/-- Every tournament with `2 * (i + j)` vertices has a division into two halves such that the pairing between the halves for the
parameters `i` and `j` has at most the defect `δ`. -/
def HalvingBound (i j : ℕ) (δ : ℝ) : Prop :=
  ∀ L : Fin (2 * (i + j)) → Fin (2 * (i + j)) → Prop, IsTournament L → ∃ e : Fin (i + j) ⊕ Fin (i + j) ≃ Fin (2 * (i + j)),
    ((i * j : ℕ) : ℝ) ≤ pairRank (fun p u => L (e (Sum.inr p)) (e (Sum.inl u))) i j j i + δ

theorem RadicalBound.of_card {m k : ℕ} {B : ℝ} (h : RadicalBound m k B) {W : Type} [Fintype W] (hW : Fintype.card W = m + k + 1)
    {L : W → W → Prop} (hL : IsTournament L) : (finrank (RatFun W) (radical (var : W → RatFun W) L m k) : ℝ) ≤ B := by
  let e : Fin (m + k + 1) ≃ W := (Fintype.equivFinOfCardEq hW).symm
  have h1 := finrank_radical_equiv e L m k
  have h2 := h _ (hL.comap e.injective)
  refine le_trans ?_ h2
  exact_mod_cast h1

/-- **Doubling, for an odd number of vertices.** -/
theorem radicalBound_double {i j : ℕ} {B δ : ℝ} (h : HalvingBound i j δ) (hB : RadicalBound i j B) :
    RadicalBound (i + i) (j + j) (2 * B + 2 * δ) := by
  intro L hL
  let f : Fin (2 * (i + j)) → Fin (i + i + (j + j) + 1) := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective _
  obtain ⟨e, he⟩ := h (fun a b => L (f a) (f b)) (hL.comap hf)
  let u₀ : Fin (i + i + (j + j) + 1) := ⟨2 * (i + j), by omega⟩
  have hu : ∀ a, f a ≠ u₀ := fun a h' => by
    have h1 : (a : ℕ) = 2 * (i + j) := congrArg Fin.val h'
    have := a.isLt
    omega
  let φ : Option (Fin (i + j)) ⊕ Fin (i + j) → Fin (i + i + (j + j) + 1) :=
    Sum.elim (fun u => u.elim u₀ fun u => f (e (Sum.inl u))) fun p => f (e (Sum.inr p))
  have hφ : Function.Injective φ := by
    rintro ((_ | u) | p) ((_ | w) | q) hvw
    · rfl
    · exact absurd (Eq.symm hvw) (hu _)
    · exact absurd (Eq.symm hvw) (hu _)
    · exact absurd hvw (hu _)
    · have h1 := e.injective (hf hvw)
      rw [Sum.inl.injEq] at h1; rw [h1]
    · exact absurd (e.injective (hf hvw)) Sum.inl_ne_inr
    · exact absurd hvw (hu _)
    · exact absurd (e.injective (hf hvw)) Sum.inr_ne_inl
    · have h1 := e.injective (hf hvw)
      rw [Sum.inr.injEq] at h1; rw [h1]
  let e' : Option (Fin (i + j)) ⊕ Fin (i + j) ≃ Fin (i + i + (j + j) + 1) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega⟩)
  have h1 := radical_glue_pair hL (i := i) (j := j) (k := j) (m := i) (Fintype.card_fin _) e'
  have h2 := hB.of_card (W := Option (Fin (i + j))) (by simp) (hL.comap (f := fun u => e' (Sum.inl u)) fun u w huw =>
    Sum.inl_injective (e'.injective huw))
  have h3 := hB.of_card (W := Option (Fin (i + j))) (by simp) (hL.comap (f := fun a => e' (innerName a)) fun a b hab => by
    have h7 := e'.injective hab
    rcases a with _ | a <;> rcases b with _ | b <;> simp [innerName] at h7 ⊢
    exact h7)
  change ((i * j : ℕ) : ℝ) ≤ pairRank (fun p u => L (e' (Sum.inr p)) (e' (Sum.inl (some u)))) i j j i + δ at he
  have h4 := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h4 he
  linarith

/-- **Doubling, for an even number of vertices.** -/
theorem radicalBound_double_sub {i j : ℕ} (hj : 1 ≤ j) {B δ : ℝ} (h : HalvingBound i j δ) (hB : RadicalBound i (j - 1) B) :
    RadicalBound (i + i) (j - 1 + j) (2 * B + 2 * δ) := by
  intro L hL
  let f : Fin (2 * (i + j)) ≃ Fin (i + i + (j - 1 + j) + 1) := finCongr (by omega)
  obtain ⟨e, he⟩ := h (fun a b => L (f a) (f b)) (hL.comap f.injective)
  have h1 := radical_minus_pair hL (i := i) (j := j) (k := j - 1) (m := i) (Fintype.card_fin _) hj (e.trans f)
  have h2 := hB.of_card (W := Fin (i + j)) (by rw [Fintype.card_fin]; omega) (hL.comap (f := fun u => (e.trans f) (Sum.inl u))
    fun u w huw => Sum.inl_injective ((e.trans f).injective huw))
  have h3 := hB.of_card (W := Fin (i + j)) (by rw [Fintype.card_fin]; omega) (hL.comap (f := fun u => (e.trans f) (Sum.inr u))
    fun u w huw => Sum.inr_injective ((e.trans f).injective huw))
  rw [show j - 1 + 1 = j by omega] at h1
  change ((i * j : ℕ) : ℝ) ≤ pairRank (fun p u => L ((e.trans f) (Sum.inr p)) ((e.trans f) (Sum.inl u))) i j j i + δ at he
  have h4 := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h4 he
  linarith

theorem RadicalBound.mono {m k : ℕ} {B B' : ℝ} (h : RadicalBound m k B) (hB : B ≤ B') : RadicalBound m k B' :=
  fun L hL => (h L hL).trans hB

theorem radicalBound_mul (m k : ℕ) : RadicalBound m k (m * k) := fun L _ => by
  exact_mod_cast finrank_radical_le_mul _ L m k

theorem radicalBound_zero_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : RadicalBound m k 0 ↔ Detector (m + k + 1) (m - 1) (k - 1) := by
  rw [detector_iff, Nat.sub_add_cancel hm, Nat.sub_add_cancel hk]
  refine forall_congr' fun L => imp_congr_right fun _ => ?_
  rw [← Submodule.finrank_eq_zero (R := RatFun (Fin (m + k + 1)))]
  constructor
  · intro h
    have h1 : finrank (RatFun (Fin (m + k + 1))) (radical (var : Fin (m + k + 1) → RatFun (Fin (m + k + 1))) L m k) ≤ 0 := by
      exact_mod_cast h
    omega
  · intro h; rw [h]; simp

theorem radicalBound_two (k : ℕ) : RadicalBound 2 k 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (radicalBound_mul 2 0).mono (by simp)
  · rw [radicalBound_zero_iff (by norm_num) hk]
    exact detector_small (by omega) (Or.inl (by norm_num))

end Halvings

end OddCrossing
