import Coal.Steps
import Coal.Potential

/-!
The voter model on a finite reversible chain, started from any opinions.  The place `v` takes the
opinion of the place `y` at rate `q v y`.  The mean time until all places have the same opinion is
less than the largest mean round trip of one walker.
-/

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] {O : Type*}

/-! ### Statement -/

/-- All places have the same opinion. -/
def Consensus (V O : Type*) : Set (V → O) := {ξ | ∀ x y, ξ x = ξ y}

/-- **The voter model**, `ξ x` the opinion of `x`: the place `v` takes the opinion of `y` at rate
`q v y`. -/
noncomputable def voterRate [MeasurableSpace O] (C : Rev V) (ξ : V → O) : Measure (V → O) :=
  ∑ v, ∑ y, ENNReal.ofReal (C.q v y) • Measure.dirac (update ξ v (ξ y))

variable [Fintype O] [DecidableEq O] [MeasurableSpace O] [DiscreteMeasurableSpace O]

omit [DecidableEq V] [DecidableEq O] in
instance : DiscreteMeasurableSpace (V → O) := by
  have h1 : MeasurableSingletonClass (V → O) := by infer_instance
  have h2 : Countable (V → O) := by infer_instance
  infer_instance

/-- **The mean time to consensus**, from the opinions `ξ` at the start. -/
noncomputable def consensusTime (C : Rev V) (ξ : V → O) : ℝ≥0∞ :=
  meanHit (voterRate C) (Consensus V O) ξ

/-- The mean time in which one walker that starts at `x` reaches `y`. -/
noncomputable def hitTime [MeasurableSpace V] [DiscreteMeasurableSpace V] (C : Rev V) (x y : V) :
    ℝ≥0∞ := meanHit (walkRate C) {y} x

/-- **The largest commute time**: the largest mean time for a walker to go from one place to another
and back. -/
noncomputable def commuteTime [MeasurableSpace V] [DiscreteMeasurableSpace V] (C : Rev V) : ℝ≥0∞ :=
  ⨆ x, ⨆ y, hitTime C x y + hitTime C y x

/-! ### The rates -/

variable (C : Rev V)

omit [Fintype O] [DecidableEq O] [DiscreteMeasurableSpace O] in
theorem lintegral_voterRate [DiscreteMeasurableSpace (V → O)] (ξ : V → O) (f : (V → O) → ℝ≥0∞) :
    ∫⁻ ζ, f ζ ∂voterRate C ξ = ∑ v, ∑ y, ENNReal.ofReal (C.q v y) * f (update ξ v (ξ y)) := by
  unfold voterRate
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun v _ => ?_
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun y _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [DecidableEq O] in
theorem voterRate_univ (ξ : V → O) :
    voterRate C ξ Set.univ = ENNReal.ofReal (∑ v, C.out v) := by
  have h := lintegral_voterRate C ξ fun _ => 1
  rw [lintegral_one] at h
  rw [h, ENNReal.ofReal_sum_of_nonneg fun v _ => Rev.out_nonneg v]
  refine sum_congr rfl fun v _ => ?_
  unfold Rev.out
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => C.q_nonneg v y]
  simp

omit [DecidableEq O] in
theorem voter_ne_top (ξ : V → O) : voterRate C ξ Set.univ ≠ ∞ := by
  rw [voterRate_univ]
  exact ENNReal.ofReal_ne_top

/-! ### All opinions together -/

namespace Rev

variable {C} {m : V → V → ℝ} {T : ℝ}

/-- The places that do not hold the opinion `o`. -/
def others (ξ : V → O) (o : O) : Finset V := univ.filter fun x => ξ x ≠ o

omit [DecidableEq V] [Fintype O] [MeasurableSpace O] [DiscreteMeasurableSpace O] in
theorem mem_others {ξ : V → O} {o : O} {x : V} : x ∈ others ξ o ↔ ξ x ≠ o := by simp [others]

omit [Fintype O] [MeasurableSpace O] [DiscreteMeasurableSpace O] in
theorem others_update (ξ : V → O) (o : O) (v y : V) : others (update ξ v (ξ y)) o =
    if y ∈ others ξ o then insert v (others ξ o) else (others ξ o).erase v := by
  ext x
  by_cases hx : x = v
  · subst hx
    by_cases hy : ξ y = o <;> simp [mem_others, hy]
  · by_cases hy : ξ y = o <;> simp [mem_others, hy, hx]

omit [DecidableEq V] [MeasurableSpace O] [DiscreteMeasurableSpace O] in
/-- Every place has exactly one opinion. -/
theorem sum_mass_others (ξ : V → O) : ∑ o, (1 - C.mass (others ξ o)) = 1 := by
  have h1 : ∀ o, 1 - C.mass (others ξ o) = ∑ x, if ξ x = o then C.pi x else 0 := by
    intro o
    have h2 : C.mass (others ξ o) = ∑ x, if ξ x = o then 0 else C.pi x := by
      unfold mass others
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : ξ x = o <;> simp [h]
    rw [h2, ← C.pi_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  simp only [h1]
  rw [sum_comm]
  simp [C.pi_sum]

/-- The potential of all opinions together. -/
noncomputable def total (C : Rev V) (m : V → V → ℝ) (T : ℝ) (ξ : V → O) : ℝ :=
  ∑ o, C.pot m T (others ξ o)

omit [MeasurableSpace O] [DiscreteMeasurableSpace O] in
theorem total_nonneg (hm : C.IsHit m) (hT0 : 0 ≤ T) (ξ : V → O) : 0 ≤ C.total m T ξ :=
  sum_nonneg fun _ _ => pot_nonneg hm hT0 _

omit [MeasurableSpace O] [DiscreteMeasurableSpace O] in
/-- Until consensus the total potential decreases, on average, at a rate of at least `1`. -/
theorem total_drift (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    {ξ : V → O} (hξ : ξ ∉ Consensus V O) :
    1 + ∑ v, ∑ y, C.q v y * C.total m T (update ξ v (ξ y)) ≤ (∑ v, C.out v) * C.total m T ξ := by
  have hne : ∀ o, (others ξ o).Nonempty := by
    intro o
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hξ
    have h1 : ∀ x, ξ x = o := fun x => by
      by_contra hx
      have := mem_others.2 hx
      rw [h] at this
      exact notMem_empty x this
    intro x y
    rw [h1 x, h1 y]
  have h1 := sum_le_sum fun o (_ : o ∈ (univ : Finset O)) => pot_drift hm h0 hT (hne o)
  rw [sum_neg_distrib, sum_mass_others] at h1
  have h2 : ∑ o, ∑ v, ∑ y, C.q v y * (C.pot m T (if y ∈ others ξ o then insert v (others ξ o)
      else (others ξ o).erase v) - C.pot m T (others ξ o)) =
      ∑ v, ∑ y, C.q v y * C.total m T (update ξ v (ξ y)) - (∑ v, C.out v) * C.total m T ξ := by
    rw [sum_comm, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold out
    rw [sum_comm, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold total
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [others_update]
    ring
  rw [h2] at h1
  linarith

omit [MeasurableSpace O] [DiscreteMeasurableSpace O] in
theorem total_le (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    (hT0 : 0 ≤ T) (ξ : V → O) :
    C.total m T ξ ≤ (1 - 2 / 3 * ∑ o, (∑ x with ξ x = o, C.pi x) ^ 3) * T := by
  have h1 : ∀ o, 1 - C.mass (others ξ o) = ∑ x with ξ x = o, C.pi x := by
    intro o
    have := sum_filter_add_sum_filter_not univ (fun x => ξ x = o) C.pi
    rw [C.pi_sum] at this
    unfold mass others
    linarith
  unfold total
  calc _ ≤ ∑ o, ((1 - C.mass (others ξ o)) - 2 / 3 * (1 - C.mass (others ξ o)) ^ 3) * T :=
        sum_le_sum fun o _ => pot_le hm h0 hT hT0 _
    _ = _ := by
        rw [← sum_mul, sum_sub_distrib, sum_mass_others, ← mul_sum]
        simp only [h1]

end Rev

/-- **The voter model**, with the mean hitting times given by first-step equations. -/
theorem consensusTime_le_of {C : Rev V} {m : V → V → ℝ} {T : ℝ} (hm : C.IsHit m)
    (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T) (hT0 : 0 ≤ T) (ξ : V → O) :
    consensusTime C ξ ≤ ENNReal.ofReal (C.total m T ξ) := by
  refine meanHit_le (F := fun ξ => ENNReal.ofReal (C.total m T ξ)) (voter_ne_top C)
    (fun ξ hξ _ => ?_) ξ
  have h1 := Rev.total_drift hm h0 hT hξ
  have hF := fun ζ : V → O => Rev.total_nonneg (C := C) hm hT0 ζ
  have h2 : 0 ≤ ∑ v, ∑ y, C.q v y * C.total m T (update ξ v (ξ y)) :=
    sum_nonneg fun v _ => sum_nonneg fun y _ => mul_nonneg (C.q_nonneg v y) (hF _)
  have h3 : ∫⁻ ζ, ENNReal.ofReal (C.total m T ζ) ∂voterRate C ξ =
      ENNReal.ofReal (∑ v, ∑ y, C.q v y * C.total m T (update ξ v (ξ y))) := by
    rw [lintegral_voterRate, ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun y _ =>
      mul_nonneg (C.q_nonneg v y) (hF _)]
    refine sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (C.q_nonneg v y) (hF _)]
    exact sum_congr rfl fun y _ => (ENNReal.ofReal_mul (C.q_nonneg v y)).symm
  rw [h3, voterRate_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2,
    ← ENNReal.ofReal_mul (sum_nonneg fun v _ => Rev.out_nonneg v)]
  exact ENNReal.ofReal_le_ofReal h1

end Coal
