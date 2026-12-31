import OddCrossing.Partition.Average
import OddCrossing.MinDegree.Doubling

/-! A lower bound from the edges at the vertices of a small set `H`: In a random partition `S`, `V ∖ S` only the edges
between `S ∩ H` and `V ∖ S` are used, with the parameter `q = 1`, for which there is no condition at the vertices. If all
neighbours of the vertices in `H` are in a set `T`, then only the size of `T` matters. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The inequality for one partition. -/
theorem cut_bound_large {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1)
    {H T : Finset V} (hT : ∀ f, dA G f ∈ H → dB G f ∈ T) (S : Finset V) (p : ℕ) :
    2 * ((p : ℤ) * ((Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} : ℤ) - 2 * #H -
      (p + 1) * #(T \ S))) ≤ oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val := by
  have hB : ∀ e : {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H}, (cutB S e.val).val ∈ T \ S := by
    intro e
    refine mem_sdiff.mpr ⟨?_, (cutB S e.val).property⟩
    rcases cut_ends S e.val with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := hT (e.val.val, true) (by simp only [dA, ite_true]; rw [h1]; exact e.property)
      simp only [dB, ite_true] at h3; rwa [h2] at h3
    · have h3 := hT (e.val.val, false) (by simp only [dA, Bool.false_eq_true, ite_false]; rw [h2]; exact e.property)
      simp only [dB, Bool.false_eq_true, ite_false] at h3; rwa [h1] at h3
  let a : {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} → {v : {v // v ∈ S} // v.val ∈ H} :=
    fun e => ⟨cutA S e.val, e.property⟩
  let b : {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} → {v // v ∈ T \ S} :=
    fun e => ⟨(cutB S e.val).val, hB e⟩
  have hinj : ∀ e f, a e = a f → b e = b f → e = f := fun e f h1 h2 =>
    Subtype.ext (cut_injective S e.val f.val (congrArg Subtype.val h1) (Subtype.ext (Subtype.mk.inj h2)))
  have hA : Fintype.card {v : {v // v ∈ S} // v.val ∈ H} ≤ #H := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun v => ⟨v.val.val, v.property⟩) fun v w h =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have h0 : (0 : ℤ) ≤ oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val :=
    Int.natCast_nonneg _
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  by_cases h' : p < Fintype.card {v : {v // v ∈ S} // v.val ∈ H} ∨ 1 < #(T \ S)
  · have h1 := par_bound_detector (a := a) (b := b) (J := fun e f => parityForm G ρ ε e.val.val f.val.val) hinj
      ((par_of_ends (ρ := ρ) (cut_ends (G := G) S) Subtype.val_injective Subtype.val_injective
        (fun i j h' => j.property (h' ▸ i.property)) Subtype.val_injective hε).comap Subtype.val
          (fun w : {v // v ∈ T \ S} => (⟨w.val, (mem_sdiff.mp w.property).2⟩ : {v // v ∉ S})) Subtype.val
          Subtype.val_injective (fun v w h => Subtype.ext (Subtype.mk.inj h)) Subtype.val_injective (fun _ => rfl)
          fun _ => rfl) p 1 (by
            rw [Fintype.card_coe]; exact h')
      fun i hi => radical_of_detector le_rfl hi (detector_small (by omega) (Or.inl (by omega)))
    have h2 : oddCard a b (fun e f => parityForm G ρ ε e.val.val f.val.val) ≤
        oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val := by
      apply Nat.card_le_card_of_injective (fun fg => ⟨(fg.val.1.val, fg.val.2.val),
        fun h => fg.property.1 (Subtype.ext h), fun h => fg.property.2.1 (Subtype.ext (congrArg (fun w : {v // v ∉ S} => w.val) h)),
        fg.property.2.2⟩)
      intro fg fg' h
      have h4 := Prod.mk.inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (Subtype.ext h4.1) (Subtype.ext h4.2))
    have h3 : (oddCard a b (fun e f => parityForm G ρ ε e.val.val f.val.val) : ℤ) ≤
        oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val := by exact_mod_cast h2
    refine le_trans ?_ (h1.trans h3)
    rw [Fintype.card_coe]
    have h4 : (Fintype.card {v : {v // v ∈ S} // v.val ∈ H} : ℤ) ≤ #H := by exact_mod_cast hA
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    push_cast
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ hp
    linarith
  · push Not at h'
    have h1 := card_edges_le hinj
    rw [Fintype.card_coe] at h1
    have h2 : Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} ≤ #H * 1 :=
      h1.trans (Nat.mul_le_mul hA h'.2)
    have h3 : (Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} : ℤ) ≤ #H := by
      rw [mul_one] at h2; exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (p + 1) * #(T \ S) := by positivity
    have h5 : (0 : ℤ) ≤ #H := Int.natCast_nonneg _
    have h6 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith :
      (Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} : ℤ) - 2 * #H - (p + 1) * #(T \ S) ≤ 0)
    linarith

/-- The expected number of the vertices in `T` that are not in the random set. -/
theorem sum_wt_sdiff {α β : ℝ} (h : α + β = 1) (T : Finset V) : ∑ S : Finset V, wt α β S * #(T \ S) = β * #T := by
  have h1 : ∀ S : Finset V, wt α β S * #(T \ S) = ∑ v ∈ T, if (∅ : Finset V) ⊆ S ∧ Disjoint {v} S then wt α β S else 0 := by
    intro S
    have h2 : T \ S = {v ∈ T | v ∉ S} := by ext v; simp
    rw [h2, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases h3 : v ∈ S <;> simp [h3]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, sum_congr rfl fun v _ => sum_wt h ∅ {v} (disjoint_empty_left _)]
  simp [mul_comm]

/-- The expected number of the used edges. -/
theorem sum_wt_large {α β : ℝ} (h : α + β = 1) (H : Finset V) :
    ∑ S : Finset V, wt α β S * Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} =
      α * β * ∑ v ∈ H, (degree G v : ℝ) := by
  have key : ∀ x y : V, x ≠ y → ∑ S : Finset V, (if x ∈ S ∧ y ∉ S then wt α β S else 0) = α * β := by
    intro x y hxy
    have := sum_wt h {x} {y} (by simpa using hxy)
    simpa using this
  -- the number for one partition
  have h1 : ∀ S : Finset V, (Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} : ℝ) =
      ∑ e, ((if G.src e ∈ S ∧ G.dst e ∉ S then (if G.src e ∈ H then 1 else 0) else 0) +
        if G.dst e ∈ S ∧ G.src e ∉ S then (if G.dst e ∈ H then (1 : ℝ) else 0) else 0) := by
    intro S
    have h2 : Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} =
        #{e | (G.src e ∈ S ∧ G.dst e ∉ S ∧ G.src e ∈ H) ∨ (G.dst e ∈ S ∧ G.src e ∉ S ∧ G.dst e ∈ H)} := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact
        { toFun := fun e => ⟨e.val.val, by
            have h3 := e.property
            unfold cutA at h3
            rcases e.val.property with h4 | h4
            · left; rw [dite_eq_left h4.1] at h3; exact ⟨h4.1, h4.2, h3⟩
            · right; rw [dite_eq_right h4.1] at h3; exact ⟨h4.2, h4.1, h3⟩⟩
          invFun := fun e => ⟨⟨e.val, by
            rcases e.property with h4 | h4
            · exact Or.inl ⟨h4.1, h4.2.1⟩
            · exact Or.inr ⟨h4.2.1, h4.1⟩⟩, by
            unfold cutA
            rcases e.property with h4 | h4
            · rw [dite_eq_left h4.1]; exact h4.2.2
            · rw [dite_eq_right h4.2.1]; exact h4.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2, card_filter]
    push_cast
    apply sum_congr rfl; intro e _
    by_cases c1 : G.src e ∈ S <;> by_cases c2 : G.dst e ∈ S <;> simp [c1, c2]
  -- the sum of the degrees
  have h3 : ∑ v ∈ H, (degree G v : ℝ) = ∑ e, ((if G.src e ∈ H then 1 else 0) + if G.dst e ∈ H then (1 : ℝ) else 0) := by
    have h4 : ∀ v, (degree G v : ℝ) = ∑ e, ((if G.src e = v then 1 else 0) + if G.dst e = v then (1 : ℝ) else 0) := by
      intro v
      rw [degree_eq, card_filter]
      push_cast
      apply sum_congr rfl; intro e _
      by_cases c1 : G.src e = v
      · have c2 : G.dst e ≠ v := fun h' => G.loopless e (c1.trans h'.symm)
        simp [c1, c2]
      · simp [c1]
    rw [sum_congr rfl fun v _ => h4 v, sum_comm]
    apply sum_congr rfl; intro e _
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  rw [h3, mul_sum]
  simp only [h1, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  have h5 : ∀ S : Finset V, wt α β S * ((if G.src e ∈ S ∧ G.dst e ∉ S then (if G.src e ∈ H then 1 else 0) else 0) +
      if G.dst e ∈ S ∧ G.src e ∉ S then (if G.dst e ∈ H then (1 : ℝ) else 0) else 0) =
      (if G.src e ∈ H then 1 else 0) * (if G.src e ∈ S ∧ G.dst e ∉ S then wt α β S else 0) +
        (if G.dst e ∈ H then 1 else 0) * if G.dst e ∈ S ∧ G.src e ∉ S then wt α β S else 0 := by
    intro S
    split_ifs <;> ring
  rw [sum_congr rfl fun S _ => h5 S, sum_add_distrib, ← mul_sum, ← mul_sum, key _ _ (G.loopless e),
    key _ _ (G.loopless e).symm]
  ring

/-- The inequality for a random partition. -/
theorem average_inequality_large (G : Graph V E) {H T : Finset V} (hT : ∀ f, dA G f ∈ H → dB G f ∈ T) (p : ℕ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) :
    (p : ℝ) * (α * β * ∑ v ∈ H, (degree G v : ℝ) - 2 * #H - (p + 1) * (β * #T)) ≤
      4 * α ^ 2 * β ^ 2 * independentOddCrossingNumber G := by
  obtain ⟨D, hDn⟩ := exists_independentOddCount G
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  have h1 := sum_wt_odd h (ρ := ρ) (ε := ε) D hJ
  obtain ⟨c, hc⟩ : ∃ c : Finset V → ℝ, ∀ S, c S =
      Fintype.card {e : {e // sep S (G.src e) (G.dst e)} // (cutA S e).val ∈ H} := ⟨_, fun _ => rfl⟩
  have h2 : ∀ S : Finset V, wt α β S * (2 * ((p : ℝ) * (c S - 2 * #H - (p + 1) * #(T \ S)))) ≤
      wt α β S * (oddCard (cutA (G := G) S) (cutB (G := G) S) fun e f => parityForm G ρ ε e.val f.val) := by
    intro S
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hα hβ S)
    have h3 := cut_bound_large (G := G) (ρ := ρ) hε hT S p
    rw [hc]
    exact_mod_cast h3
  have h3 := sum_le_sum (s := univ) fun S _ => h2 S
  rw [h1, hDn] at h3
  have h4 : ∑ S : Finset V, wt α β S * c S = α * β * ∑ v ∈ H, (degree G v : ℝ) := by
    simp only [hc]; exact sum_wt_large h H
  have h5 : ∑ S : Finset V, wt α β S * (2 * ((p : ℝ) * (c S - 2 * #H - (p + 1) * #(T \ S)))) =
      2 * ((p : ℝ) * (α * β * ∑ v ∈ H, (degree G v : ℝ) - 2 * #H - (p + 1) * (β * #T))) := by
    have h7 : ∀ S : Finset V, wt α β S * (2 * ((p : ℝ) * (c S - 2 * #H - (p + 1) * #(T \ S)))) =
        2 * p * (wt α β S * c S) - 2 * p * (2 * #H) * wt α β S - 2 * p * (p + 1) * (wt α β S * #(T \ S)) := by
      intro S; ring
    rw [sum_congr rfl fun S _ => h7 S, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h4,
      sum_wt_one h, sum_wt_sdiff h]
    ring
  rw [h5] at h3
  linarith

/-- If many edges have an endpoint in a set `H` of few vertices, then the crossing number is large. All neighbours of the
vertices in `H` are in `T`. -/
theorem large_degree_bound_of_neighbors (G : Graph V E) {H T : Finset V} (hT : ∀ f, dA G f ∈ H → dB G f ∈ T) {n h D : ℝ}
    (hn : n = #T) (hh : h = #H) (hD : D = ∑ v ∈ H, (degree G v : ℝ)) (hn0 : 0 < n) (hh0 : 0 < h) (h1 : 16 * h ≤ D)
    (h2 : 32 * n ≤ D) : D ^ 3 / (4096 * n * h) ≤ independentOddCrossingNumber G := by
  have hD0 : 0 < D := by linarith
  set β := 8 * h / D with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by rw [hβ, div_le_iff₀ hD0]; linarith
  have hβD : β * D = 8 * h := by rw [hβ]; field_simp
  -- the number of the vertices of the complete graph
  set z := D / (8 * n) with hz
  have hz4 : 4 ≤ z := by rw [hz, le_div_iff₀ (by positivity)]; linarith
  have hzn : z * n = D / 8 := by rw [hz]; field_simp
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, (p : ℝ) + 1 ≤ z ∧ z ≤ p + 2 := by
    have h3 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
    refine ⟨⌊z⌋₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub h3]
      have := Nat.floor_le (by linarith : 0 ≤ z)
      push_cast; linarith
    · rw [Nat.cast_sub h3]
      have := (Nat.lt_floor_add_one z).le
      push_cast; linarith
  have hpz : z / 2 ≤ p := by linarith
  have key := average_inequality_large G hT p (α := 1 - β) (β := β) (by linarith) hβ0.le (by ring)
  rw [← hn, ← hh, ← hD] at key
  have h3 : h ≤ (1 - β) * β * D - 2 * h - (p + 1) * (β * n) := by
    have e1 : (1 - β) * β * D = (1 - β) * (8 * h) := by rw [mul_assoc, hβD]
    have e2 : ((p : ℝ) + 1) * (β * n) ≤ h := by
      calc ((p : ℝ) + 1) * (β * n) ≤ z * (β * n) := mul_le_mul_of_nonneg_right hp1 (by positivity)
        _ = β * D / 8 := by rw [mul_left_comm, hzn]; ring
        _ = h := by rw [hβD]; ring
    rw [e1]; nlinarith
  have h4 : z / 2 * h ≤ 4 * β ^ 2 * independentOddCrossingNumber G := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hw : (0 : ℝ) ≤ independentOddCrossingNumber G := Nat.cast_nonneg _
    calc z / 2 * h ≤ p * h := mul_le_mul_of_nonneg_right hpz hh0.le
      _ ≤ p * ((1 - β) * β * D - 2 * h - (p + 1) * (β * n)) := mul_le_mul_of_nonneg_left h3 hp0
      _ ≤ 4 * (1 - β) ^ 2 * β ^ 2 * independentOddCrossingNumber G := key
      _ ≤ 4 * β ^ 2 * independentOddCrossingNumber G := by
          apply mul_le_mul_of_nonneg_right _ hw
          have : (1 - β) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg β]
  have h5 : 0 < 4 * β ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ h5
  refine le_trans (le_of_eq ?_) h4
  rw [hβ, hz]
  field_simp
  norm_num

end OddCrossing
