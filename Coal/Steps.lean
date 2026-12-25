import Coal.Theorem

/-!
Discrete time: the mean number of steps until a set is entered.  Then two criteria that bound mean
times from above, and uniformization, which turns a chain in continuous time into one in discrete
time with the same mean times.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Coal

variable {S : Type*} [MeasurableSpace S]

/-! ### Definitions -/

omit [MeasurableSpace S] in
/-- The number of steps until the trajectory is in `A`; it is `∞` if it never is. -/
noncomputable def hitStep (A : Set S) (ω : ℕ → S) : ℝ≥0∞ := ⨅ (n : ℕ) (_ : ω n ∈ A), (n : ℝ≥0∞)

/-- **The mean number of steps** until the chain with transition laws `κ`, started in `s₀`, is
in `A`. -/
noncomputable def meanSteps [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S)
    (A : Set S) (s₀ : S) : ℝ≥0∞ := ∫⁻ ω, hitStep A ω ∂chain κ s₀

/-- One step of the chain, acting on functions. -/
noncomputable def avg (κ : S → Measure S) (g : S → ℝ≥0∞) (s : S) : ℝ≥0∞ := ∫⁻ y, g y ∂κ s

/-- The part of the mean number of steps that comes from the first `N` steps. -/
noncomputable def tally (κ : S → Measure S) (A : Set S) (N : ℕ) (s : S) : ℝ≥0∞ :=
  ∑ n ∈ range N, Aᶜ.indicator ((killed κ A)^[n] fun _ => 1) s

/-- **Uniformization**: the law of the state after a step of length `δ`, for a chain with jump rates
`rate`.  The chain jumps with probability `δ` times the total rate. -/
noncomputable def unif (δ : ℝ≥0∞) (rate : S → Measure S) (s : S) : Measure S :=
  (1 - δ * rate s Set.univ) • Measure.dirac s + δ • rate s

/-! ### The mean number of steps as a sum -/

omit [MeasurableSpace S] in
theorem hitStep_eq_tsum (A : Set S) (ω : ℕ → S) : hitStep A ω = ∑' n, before A n ω := by
  classical
  by_cases h : ∃ n, ω n ∈ A
  · have h1 : hitStep A ω = (Nat.find h : ℝ≥0∞) := by
      apply le_antisymm
      · exact iInf₂_le (Nat.find h) (Nat.find_spec h)
      · refine le_iInf₂ fun n hn => ?_
        exact_mod_cast Nat.find_min' h hn
    rw [h1, tsum_eq_sum (s := range (Nat.find h))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro n hn
        exact before_of fun k hk => Nat.find_min h (hk.trans_lt (mem_range.1 hn))
    · intro n hn
      refine before_of_not fun h2 => ?_
      exact h2 (Nat.find h) (not_lt.1 fun h3 => hn (mem_range.2 h3)) (Nat.find_spec h)
  · push Not at h
    have h1 : hitStep A ω = ∞ := by
      simp only [hitStep, iInf_eq_top]
      exact fun n hn => absurd hn (h n)
    have h2 : (fun n => before A n ω) = fun _ => 1 := by
      funext n
      exact before_of fun k _ => h k
    rw [h1, h2]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm

variable [DiscreteMeasurableSpace S] [Countable S] {κ : S → Measure S} {rate : S → Measure S}
  {A : Set S} {s₀ : S} {δ : ℝ≥0∞}

theorem meanSteps_eq_iSup (hκ : ∀ s, IsProbabilityMeasure (κ s)) (s₀ : S) :
    meanSteps κ A s₀ = ⨆ N, tally κ A N s₀ := by
  have hb : ∀ n, Measurable fun ω : ℕ → S => before A n ω := by
    intro n
    have : (fun ω : ℕ → S => before A n ω) = fun ω => beforeF A n fun i => ω i := by
      funext ω
      rw [beforeF_eq]
    rw [this]
    exact (measurable_beforeF A n).comp (by fun_prop)
  have h1 : ∀ n, ∫⁻ ω, before A n ω ∂chain κ s₀ =
      Aᶜ.indicator ((killed κ A)^[n] fun _ => 1) s₀ := by
    intro n
    rw [← lintegral_before hκ]
    simp only [mul_one]
  unfold meanSteps tally
  simp only [hitStep_eq_tsum]
  rw [lintegral_tsum fun n => (hb n).aemeasurable, ENNReal.tsum_eq_iSup_nat]
  simp only [h1]

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem tally_zero (s : S) : tally κ A 0 s = 0 := by simp [tally]

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem tally_of_mem {s : S} (hs : s ∈ A) (N : ℕ) : tally κ A N s = 0 := by
  unfold tally
  exact sum_eq_zero fun n _ => Set.indicator_of_notMem (s := Aᶜ) (fun h => h hs) _

theorem tally_succ {s : S} (hs : s ∉ A) (N : ℕ) :
    tally κ A (N + 1) s = 1 + ∫⁻ y, tally κ A N y ∂κ s := by
  unfold tally
  rw [sum_range_succ', add_comm, lintegral_finsetSum _ fun n _ => measurable_of_countable _]
  congr 1
  · exact Set.indicator_of_mem (s := Aᶜ) hs _
  · refine sum_congr rfl fun n _ => ?_
    rw [Set.indicator_of_mem (s := Aᶜ) hs, Function.iterate_succ_apply']
    rfl

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem tally_mono (s : S) : Monotone fun N => tally κ A N s := by
  refine monotone_nat_of_le_succ fun N => ?_
  unfold tally
  rw [sum_range_succ]
  exact le_self_add

theorem meanSteps_of_mem (hκ : ∀ s, IsProbabilityMeasure (κ s)) {s : S} (hs : s ∈ A) :
    meanSteps κ A s = 0 := by
  rw [meanSteps_eq_iSup hκ]
  simp [tally_of_mem hs]

theorem meanSteps_step (hκ : ∀ s, IsProbabilityMeasure (κ s)) {s : S} (hs : s ∉ A) :
    meanSteps κ A s = 1 + ∫⁻ y, meanSteps κ A y ∂κ s := by
  simp only [meanSteps_eq_iSup hκ]
  rw [lintegral_iSup (fun N => measurable_of_countable _) (fun N M h s => tally_mono s h),
    ENNReal.add_iSup]
  simp only [← tally_succ hs]
  exact ((tally_mono (κ := κ) (A := A) s).iSup_nat_add 1).symm

/-! ### Two criteria -/

/-- If `F` decreases by at least `1` in the mean in every step outside `A`, then it bounds the mean
number of steps. -/
theorem meanSteps_le (hκ : ∀ s, IsProbabilityMeasure (κ s)) {F : S → ℝ≥0∞}
    (hF : ∀ s ∉ A, F s ≠ ∞ → 1 + ∫⁻ y, F y ∂κ s ≤ F s) (s : S) : meanSteps κ A s ≤ F s := by
  rw [meanSteps_eq_iSup hκ]
  refine iSup_le fun N => ?_
  induction N generalizing s with
  | zero =>
    rw [tally_zero]
    exact zero_le
  | succ N ih =>
    by_cases hs : s ∈ A
    · rw [tally_of_mem hs]
      exact zero_le
    · by_cases ht : F s = ∞
      · rw [ht]
        exact le_top
      · rw [tally_succ hs]
        exact (add_le_add_right (lintegral_mono ih) 1).trans (hF s hs ht)

/-- If `F` decreases at a rate of at least `1` in the mean outside `A`, then it bounds the mean time
of entry. -/
theorem meanHit_le [Finite S] (hr : ∀ s, rate s Set.univ ≠ ∞) {F : S → ℝ≥0∞}
    (hF : ∀ s ∉ A, F s ≠ ∞ → 1 + ∫⁻ y, F y ∂rate s ≤ rate s Set.univ * F s) (s : S) :
    meanHit rate A s ≤ F s := by
  by_cases ht : F s = ∞
  · rw [ht]
    exact le_top
  have key : ∀ N s, part rate A N s ≤ F s := by
    intro N
    induction N with
    | zero =>
      intro s
      rw [part_zero]
      exact zero_le
    | succ N ih =>
      intro s
      by_cases hs : s ∈ A
      · rw [part_of_mem hs]
        exact zero_le
      · by_cases ht : F s = ∞
        · rw [ht]
          exact le_top
        · have h1 := hF s hs ht
          have h2 : rate s Set.univ ≠ 0 := by
            intro h
            rw [h, zero_mul] at h1
            exact absurd (le_self_add.trans h1) (by simp)
          rw [part_succ hs, lintegral_jump h2, ← mul_one_add, ← ENNReal.div_eq_inv_mul]
          refine ENNReal.div_le_of_le_mul' ((add_le_add_right (lintegral_mono ih) 1).trans h1)
  have h1 : ∫⁻ ω, spent rate A ω ∂ctmc rate s ≤ F s := by
    rw [mean_spent_eq_iSup hr]
    exact iSup_le fun N => key N s
  rw [meanHit_eq hr (ne_top_of_le_ne_top ht h1)]
  exact h1

/-! ### Uniformization -/

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem unif_prob (h : ∀ s, δ * rate s Set.univ ≤ 1) (s : S) :
    IsProbabilityMeasure (unif δ rate s) := by
  refine ⟨?_⟩
  unfold unif
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ s), smul_eq_mul, smul_eq_mul, mul_one]
  exact tsub_add_cancel_of_le (h s)

theorem lintegral_unif (f : S → ℝ≥0∞) (s : S) : ∫⁻ y, f y ∂unif δ rate s =
    (1 - δ * rate s Set.univ) * f s + δ * ∫⁻ y, f y ∂rate s := by
  unfold unif
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, smul_eq_mul]

/-- The mean time of entry and the mean time spent outside before are the same. -/
theorem meanHit_eq_spent [Finite S] (hr : ∀ s, rate s Set.univ ≠ ∞) (s : S) :
    meanHit rate A s = ∫⁻ ω, spent rate A ω ∂ctmc rate s := by
  by_cases h : ∫⁻ ω, spent rate A ω ∂ctmc rate s = ∞
  · rw [h]
    exact top_le_iff.1 (h ▸ mean_spent_le hr)
  · exact meanHit_eq hr h

/-- **Uniformization does not change mean times**: in continuous time the mean time is `δ` times the
mean number of steps of length `δ`. -/
theorem meanHit_eq_unif [Finite S] (h0 : δ ≠ 0) (h1 : δ ≠ ∞) (h : ∀ s, δ * rate s Set.univ ≤ 1)
    (s : S) : meanHit rate A s = δ * meanSteps (unif δ rate) A s := by
  have hκ := unif_prob h
  have hr : ∀ s, rate s Set.univ ≠ ∞ := by
    intro s hs
    have := h s
    rw [hs, ENNReal.mul_top h0] at this
    exact absurd this (by simp)
  apply le_antisymm
  · refine meanHit_le (F := fun s => δ * meanSteps (unif δ rate) A s) hr (fun s hs ht => ?_) s
    have h2 := meanSteps_step hκ hs
    rw [lintegral_unif] at h2
    set M := meanSteps (unif δ rate) A with hM
    have hMs : M s ≠ ∞ := fun h' => ht (by rw [h', ENNReal.mul_top h0])
    have h3 : (1 - δ * rate s Set.univ) * M s + δ * rate s Set.univ * M s = M s := by
      rw [← add_mul, tsub_add_cancel_of_le (h s), one_mul]
    have h4 : (1 - δ * rate s Set.univ) * M s ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hMs
    have h5 : δ * rate s Set.univ * M s = 1 + δ * ∫⁻ y, M y ∂rate s := by
      have e : (1 - δ * rate s Set.univ) * M s + δ * rate s Set.univ * M s =
          (1 - δ * rate s Set.univ) * M s + (1 + δ * ∫⁻ y, M y ∂rate s) := by
        rw [h3]
        nth_rewrite 1 [h2]
        ring
      exact (ENNReal.add_right_inj h4).1 e
    change 1 + ∫⁻ y, δ * M y ∂rate s ≤ _
    rw [lintegral_const_mul _ (measurable_of_countable M), ← h5]
    exact le_of_eq (by ring)
  · have h2 : meanSteps (unif δ rate) A s ≤ δ⁻¹ * meanHit rate A s := by
      refine meanSteps_le (F := fun s => δ⁻¹ * meanHit rate A s) hκ (fun s hs ht => ?_) s
      rw [lintegral_unif, lintegral_const_mul _ (measurable_of_countable _)]
      set H := meanHit rate A with hH
      have hne : rate s Set.univ ≠ 0 := by
        intro h'
        apply ht
        have : H s = ∞ := by
          rw [hH, meanHit_eq_spent hr, mean_spent_step hr hs, h', ENNReal.inv_zero, top_add]
        rw [this, ENNReal.mul_top (ENNReal.inv_ne_zero.2 h1)]
      have h3 : rate s Set.univ * H s = 1 + ∫⁻ y, H y ∂rate s := by
        have h4 := mean_spent_step hr hs
        simp only [← meanHit_eq_spent hr] at h4
        rw [lintegral_jump hne, ← mul_one_add] at h4
        change H s = _ at h4
        rw [h4, ← mul_assoc, ENNReal.mul_inv_cancel hne (hr s), one_mul]
      have h5 : (1 - δ * rate s Set.univ) * (δ⁻¹ * H s) + δ * rate s Set.univ * (δ⁻¹ * H s) =
          δ⁻¹ * H s := by
        rw [← add_mul, tsub_add_cancel_of_le (h s), one_mul]
      have h6 : δ * δ⁻¹ = 1 := ENNReal.mul_inv_cancel h0 h1
      refine le_of_eq ?_
      calc 1 + ((1 - δ * rate s Set.univ) * (δ⁻¹ * H s) + δ * (δ⁻¹ * ∫⁻ y, H y ∂rate s))
          = (1 - δ * rate s Set.univ) * (δ⁻¹ * H s) + (1 + ∫⁻ y, H y ∂rate s) := by
            rw [← mul_assoc δ, h6, one_mul]
            ring
        _ = (1 - δ * rate s Set.univ) * (δ⁻¹ * H s) + δ * rate s Set.univ * (δ⁻¹ * H s) := by
            rw [← h3]
            congr 1
            calc _ = (δ * δ⁻¹) * (rate s Set.univ * H s) := by rw [h6, one_mul]
              _ = _ := by ring
        _ = _ := h5
    calc δ * meanSteps (unif δ rate) A s ≤ δ * (δ⁻¹ * meanHit rate A s) := mul_le_mul_right h2 _
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]

end Coal
