import OddCrossing.Pairing.Rules
import OddCrossing.Parity.GoodCycle

/-! **The local form for the smaller degree three.** The two theorems about the parity give a halving with a pairing of full rank for every
tournament with an even number of vertices, and the gluing theorems give the local form for twice the degrees. -/

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

/-- **Every tournament with `2 * (2 + j)` vertices has a halving with a pairing of full rank** for the parameters `2` and `j`. -/
theorem halvingBound_two {j : ℕ} (hj : 1 ≤ j) : HalvingBound 2 j 0 := by
  refine halvingBound_of_sets fun L hL => ?_
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' j
  · obtain ⟨X₀, X₁, X₂, X₃, hX, p01, p12, p23, p30⟩ :=
      TournamentParity.exists_goodCycle (s + 1) (by omega) (by rw [Fintype.card_fin]; omega) L hL
    exact exists_sets_of_goodCycle hL (by omega) hj hX p01 p12 p23 p30
  · obtain ⟨X₀, X₁, X₂, X₃, k₁, k₂, hX, hk, ha, hb, hQ⟩ :=
      TournamentParity.exists_ruleQ (s + 1) (by omega) (by rw [Fintype.card_fin]; omega) L hL
    exact exists_sets_of_ruleQ hL (by omega) hj hX hk ha hb hQ

/-- **The local form for the smaller degree three is never degenerate**: For every `d ≥ 6` and every tournament with `d` vertices the
form on the polynomials of degree at most `3` in the first variable and at most `d - 6` in the second variable is nonsingular. -/
theorem detector_three {d : ℕ} (hd : 6 ≤ d) : Detector d 3 (d - 6) := by
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (d - 4)
  · have h1 := radicalBound_double_sub (j := j) (by omega) (halvingBound_two (by omega)) (radicalBound_two (j - 1))
    rw [show (2 : ℝ) * 0 + 2 * 0 = 0 by norm_num, radicalBound_zero_iff (by norm_num) (by omega)] at h1
    rwa [show 2 + 2 + (j - 1 + j) + 1 = d by omega, show 2 + 2 - 1 = 3 from rfl, show j - 1 + j - 1 = d - 6 by omega] at h1
  · have h1 := radicalBound_double (halvingBound_two (j := j) (by omega)) (radicalBound_two j)
    rw [show (2 : ℝ) * 0 + 2 * 0 = 0 by norm_num, radicalBound_zero_iff (by norm_num) (by omega)] at h1
    rwa [show 2 + 2 + (j + j) + 1 = d by omega, show 2 + 2 - 1 = 3 from rfl, show j + j - 1 = d - 6 by omega] at h1

end OddCrossing
