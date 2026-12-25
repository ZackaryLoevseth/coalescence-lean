import Coal.Chain

/-!
Markov chains in continuous time, built in the usual way from the states they visit and independent
exponential waiting times, and the mean time until a set of states is entered.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Coal

variable {S : Type*} [MeasurableSpace S]

/-! ### Definitions -/

/-- The law of the next state, for a chain that jumps from `s` into a set `B` at rate `rate s B`.
A state with total rate `0` is never left. -/
noncomputable def jump (rate : S → Measure S) (s : S) : Measure S :=
  if rate s Set.univ = 0 then Measure.dirac s else (rate s Set.univ)⁻¹ • rate s

/-- **The Markov chain in continuous time** with jump rates `rate`, started in `s₀`: the states
`ω.1 0, ω.1 1, …` in the order in which they are visited, and independent exponential variables
`ω.2 0, ω.2 1, …` with mean `1`. -/
noncomputable def ctmc [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S) (s₀ : S) :
    Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (chain (jump rate) s₀).prod (Measure.infinitePi fun _ => expMeasure 1)

/-- The time spent in the `n`-th state: exponential, with mean one over the total jump rate. -/
noncomputable def wait (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ω.2 n) / rate (ω.1 n) Set.univ

/-- The time at which the `n`-th state is entered. -/
noncomputable def enter (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range n, wait rate ω k

/-- At time `t` the chain is in the state `s`. -/
def StateAt (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (t : ℝ≥0∞) (s : S) : Prop :=
  ∃ n, enter rate ω n ≤ t ∧ t < enter rate ω (n + 1) ∧ ω.1 n = s

/-- The first time at which the chain is in `A`; it is `∞` if there is no such time. -/
noncomputable def hit (rate : S → Measure S) (A : Set S) (ω : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  sInf {t | ∃ s ∈ A, StateAt rate ω t s}

/-- **The mean time** until the chain started in `s₀` is in `A`. -/
noncomputable def meanHit [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S)
    (A : Set S) (s₀ : S) : ℝ≥0∞ :=
  ∫⁻ ω, hit rate A ω ∂ctmc rate s₀

/-! ### Exponential variables -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

theorem mean_exp : ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
  have h1 : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  unfold expMeasure gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ h1 (by fun_prop),
    ← lintegral_gammaPDF_eq_one (a := 2) (r := 1) two_pos one_pos]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply]
  rcases lt_or_ge x 0 with hx | hx
  · rw [gammaPDF_of_neg hx, gammaPDF_of_neg hx, zero_mul]
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by
      simp only [Real.Gamma_one]
      positivity)]
    congr 1
    rw [Real.Gamma_two, Real.Gamma_one]
    norm_num
    ring

theorem exp_pos_ae : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have h1 := cdf_expMeasure_eq one_pos 0
  rw [cdf_eq_real] at h1
  simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h1
  have h2 : expMeasure 1 (Set.Iic 0) = 0 := (measureReal_eq_zero_iff).1 h1
  rw [ae_iff]
  refine le_antisymm ((measure_mono fun x hx => ?_).trans h2.le) zero_le
  exact not_lt.1 hx

/-! ### The time of entry as a sum -/

/-- The total time spent outside `A` before `A` is entered. -/
noncomputable def spent (rate : S → Measure S) (A : Set S) (ω : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∑' n, before A n ω.1 * wait rate ω n

omit [MeasurableSpace S] in
theorem before_of {A : Set S} {n : ℕ} {ω : ℕ → S} (h : ∀ k ≤ n, ω k ∉ A) : before A n ω = 1 :=
  Set.indicator_of_mem (s := {ω : ℕ → S | ∀ k ≤ n, ω k ∉ A}) h _

omit [MeasurableSpace S] in
theorem before_of_not {A : Set S} {n : ℕ} {ω : ℕ → S} (h : ¬ ∀ k ≤ n, ω k ∉ A) :
    before A n ω = 0 :=
  Set.indicator_of_notMem (s := {ω : ℕ → S | ∀ k ≤ n, ω k ∉ A}) h _

variable {rate : S → Measure S} {A : Set S} {ω : (ℕ → S) × (ℕ → ℝ)}

theorem hit_eq_iInf (hr : ∀ s, rate s Set.univ ≠ ∞) (hω : ∀ n, 0 < ω.2 n) :
    hit rate A ω = ⨅ (n) (_ : ω.1 n ∈ A), enter rate ω n := by
  apply le_antisymm
  · refine le_iInf₂ fun n hn => ?_
    by_cases ht : enter rate ω n = ∞
    · rw [ht]
      exact le_top
    · refine sInf_le ⟨ω.1 n, hn, n, le_rfl, ?_, rfl⟩
      unfold enter at ht ⊢
      rw [sum_range_succ]
      refine ENNReal.lt_add_right ht ?_
      unfold wait
      rw [Ne, ENNReal.div_eq_zero_iff, not_or]
      exact ⟨(ENNReal.ofReal_pos.2 (hω n)).ne', hr _⟩
  · refine le_sInf ?_
    rintro t ⟨s, hs, n, h1, -, rfl⟩
    exact (iInf₂_le n hs).trans h1

theorem spent_le (hr : ∀ s, rate s Set.univ ≠ ∞) (hω : ∀ n, 0 < ω.2 n) :
    spent rate A ω ≤ hit rate A ω ∧ ((∃ n, ω.1 n ∈ A) → hit rate A ω = spent rate A ω) := by
  classical
  rw [hit_eq_iInf hr hω]
  by_cases h : ∃ n, ω.1 n ∈ A
  · have h1 : spent rate A ω = enter rate ω (Nat.find h) := by
      unfold spent enter
      rw [tsum_eq_sum (s := range (Nat.find h))]
      · refine sum_congr rfl fun n hn => ?_
        rw [before_of, one_mul]
        exact fun k hk => Nat.find_min h (hk.trans_lt (mem_range.1 hn))
      · intro n hn
        rw [before_of_not, zero_mul]
        intro h2
        exact h2 (Nat.find h) (not_lt.1 fun h3 => hn (mem_range.2 h3)) (Nat.find_spec h)
    have h2 : (⨅ (n) (_ : ω.1 n ∈ A), enter rate ω n) = enter rate ω (Nat.find h) := by
      apply le_antisymm
      · exact iInf₂_le (f := fun n (_ : ω.1 n ∈ A) => enter rate ω n) (Nat.find h) (Nat.find_spec h)
      · refine le_iInf₂ fun n hn => ?_
        unfold enter
        refine sum_le_sum_of_subset ?_
        intro k hk
        rw [mem_range] at hk ⊢
        exact hk.trans_le (Nat.find_min' h hn)
    rw [h1, h2]
    exact ⟨le_rfl, fun _ => rfl⟩
  · refine ⟨?_, fun h' => absurd h' h⟩
    push Not at h
    have : (⨅ (n) (_ : ω.1 n ∈ A), enter rate ω n) = ∞ := by
      simp only [iInf_eq_top]
      exact fun n hn => absurd hn (h n)
    rw [this]
    exact le_top

/-! ### The mean -/

variable [DiscreteMeasurableSpace S] [Countable S] {s₀ : S}

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem jump_prob (hr : ∀ s, rate s Set.univ ≠ ∞) (s : S) : IsProbabilityMeasure (jump rate s) := by
  unfold jump
  split_ifs with h
  · infer_instance
  · refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (hr s)

/-- The mean time spent in the first `N` states before `A` is entered. -/
noncomputable def part (rate : S → Measure S) (A : Set S) (N : ℕ) (s : S) : ℝ≥0∞ :=
  ∑ n ∈ range N, Aᶜ.indicator ((killed (jump rate) A)^[n] fun s => (rate s Set.univ)⁻¹) s

theorem mean_spent (hr : ∀ s, rate s Set.univ ≠ ∞) :
    ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ =
      ∑' n, Aᶜ.indicator ((killed (jump rate) A)^[n] fun s => (rate s Set.univ)⁻¹) s₀ := by
  have hb : ∀ n, Measurable fun ω : ℕ → S => before A n ω := by
    intro n
    have : (fun ω : ℕ → S => before A n ω) = fun ω => beforeF A n fun i => ω i := by
      funext ω
      rw [beforeF_eq]
    rw [this]
    exact (measurable_beforeF A n).comp (by fun_prop)
  have hg : ∀ n, Measurable fun ω : ℕ → S => (rate (ω n) Set.univ)⁻¹ := fun n =>
    (measurable_of_countable fun s => (rate s Set.univ)⁻¹).comp (measurable_pi_apply n)
  have he : ∀ n, Measurable fun e : ℕ → ℝ => ENNReal.ofReal (e n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_pi_apply n)
  have h1 : ∀ n (ω : (ℕ → S) × (ℕ → ℝ)), before A n ω.1 * wait rate ω n =
      (before A n ω.1 * (rate (ω.1 n) Set.univ)⁻¹) * ENNReal.ofReal (ω.2 n) := by
    intro n ω
    unfold wait
    rw [div_eq_mul_inv]
    ring
  unfold spent
  simp only [h1]
  rw [lintegral_tsum (f := fun n (ω : (ℕ → S) × (ℕ → ℝ)) =>
    before A n ω.1 * (rate (ω.1 n) Set.univ)⁻¹ * ENNReal.ofReal (ω.2 n)) fun n => ((((hb n).mul (hg n)).comp measurable_fst).mul
    ((he n).comp measurable_snd)).aemeasurable]
  refine tsum_congr fun n => ?_
  unfold ctmc
  rw [lintegral_prod_mul (f := fun ω : ℕ → S => before A n ω * (rate (ω n) Set.univ)⁻¹)
    (g := fun e : ℕ → ℝ => ENNReal.ofReal (e n)) ((hb n).mul (hg n)).aemeasurable
    (he n).aemeasurable]
  have h2 : ∫⁻ e : ℕ → ℝ, ENNReal.ofReal (e n) ∂Measure.infinitePi (fun _ => expMeasure 1) = 1 := by
    have h3 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => expMeasure 1)
      ENNReal.measurable_ofReal (measurable_pi_apply n)
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) n, mean_exp] at h3
    exact h3.symm
  rw [h2, mul_one]
  exact lintegral_before (jump_prob hr) A n fun s => (rate s Set.univ)⁻¹

theorem ae_pos : ∀ᵐ ω ∂ctmc rate s₀, ∀ n, 0 < ω.2 n := by
  rw [ae_all_iff]
  intro n
  have h1 : ∀ᵐ e ∂Measure.infinitePi (fun _ : ℕ => expMeasure 1), 0 < e n := by
    have h2 := exp_pos_ae
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) n] at h2
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h2
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- The first time in `A` is a random variable, so the integral in `meanHit` is its mean. -/
theorem aemeasurable_hit (hr : ∀ s, rate s Set.univ ≠ ∞) (A : Set S) (s₀ : S) :
    AEMeasurable (hit rate A) (ctmc rate s₀) := by
  classical
  have hw : ∀ k, Measurable fun ω : (ℕ → S) × (ℕ → ℝ) => wait rate ω k := fun k =>
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_snd)).div
      ((measurable_of_countable fun s => rate s Set.univ).comp
        ((measurable_pi_apply k).comp measurable_fst))
  have h1 : Measurable fun ω : (ℕ → S) × (ℕ → ℝ) => ⨅ (n) (_ : ω.1 n ∈ A), enter rate ω n := by
    refine .iInf fun n => ?_
    have h2 : (fun ω : (ℕ → S) × (ℕ → ℝ) => ⨅ (_ : ω.1 n ∈ A), enter rate ω n) =
        fun ω => if ω.1 n ∈ A then enter rate ω n else ∞ := by
      funext ω
      split_ifs with h <;> simp [h]
    rw [h2]
    refine Measurable.ite ?_ (Finset.measurable_fun_sum _ fun k _ => hw k) measurable_const
    exact ((measurable_pi_apply n).comp measurable_fst) (.of_discrete (s := A))
  refine ⟨_, h1, ?_⟩
  filter_upwards [ae_pos (rate := rate) (s₀ := s₀)] with ω hω
  exact hit_eq_iInf hr hω

/-- The mean time spent outside `A` is at most the mean time of entry. -/
theorem mean_spent_le (hr : ∀ s, rate s Set.univ ≠ ∞) :
    ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ ≤ meanHit rate A s₀ := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_pos (rate := rate) (s₀ := s₀)] with ω hω
  exact (spent_le hr hω).1

/-- They are equal if the first is finite: then `A` is entered with probability one. -/
theorem meanHit_eq [Finite S] (hr : ∀ s, rate s Set.univ ≠ ∞)
    (hfin : ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ ≠ ∞) :
    meanHit rate A s₀ = ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ := by
  have hκ := jump_prob hr
  -- `c` is a positive lower bound for the mean waiting times
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ s, c ≤ (rate s Set.univ)⁻¹ := by
    have : Nonempty S := ⟨s₀⟩
    obtain ⟨s, hs⟩ := Finite.exists_min fun s => (rate s Set.univ)⁻¹
    exact ⟨_, ENNReal.inv_ne_zero.2 (hr s), hs⟩
  set never : Set (ℕ → S) := {ω | ∀ n, ω n ∉ A} with hnever
  have hmeas : MeasurableSet never := by
    have : never = ⋂ n, {ω : ℕ → S | ω n ∈ Aᶜ} := by
      ext ω
      simp [hnever]
    rw [this]
    exact .iInter fun n => (measurable_pi_apply n) (.of_discrete)
  have h1 : chain (jump rate) s₀ never = 0 := by
    rw [mean_spent hr] at hfin
    by_contra hne
    apply hfin
    have h2 : ∀ n, c * chain (jump rate) s₀ never ≤
        Aᶜ.indicator ((killed (jump rate) A)^[n] fun s => (rate s Set.univ)⁻¹) s₀ := by
      intro n
      rw [← lintegral_before hκ, ← setLIntegral_const, ← lintegral_indicator hmeas]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ never
      · rw [Set.indicator_of_mem hω, before_of fun k _ => hω k, one_mul]
        exact hc _
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (tsum_le_tsum h2))
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero hc0 hne)).symm
  have h2 : ∀ᵐ ω ∂ctmc rate s₀, ∃ n, ω.1 n ∈ A := by
    have h3 : ∀ᵐ ω ∂chain (jump rate) s₀, ∃ n, ω n ∈ A := by
      rw [ae_iff]
      refine le_antisymm ((measure_mono fun ω hω => ?_).trans h1.le) zero_le
      have hω' : ¬ ∃ n, ω n ∈ A := hω
      push Not at hω'
      exact hω'
    exact Measure.quasiMeasurePreserving_fst.ae h3
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos (rate := rate) (s₀ := s₀), h2] with ω hω h3
  exact (spent_le hr hω).2 h3

/-! ### First steps -/

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem part_zero (s : S) : part rate A 0 s = 0 := by simp [part]

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem part_of_mem {s : S} (hs : s ∈ A) (N : ℕ) : part rate A N s = 0 := by
  unfold part
  exact sum_eq_zero fun n _ => Set.indicator_of_notMem (s := Aᶜ) (fun h => h hs) _

theorem part_succ {s : S} (hs : s ∉ A) (N : ℕ) :
    part rate A (N + 1) s = (rate s Set.univ)⁻¹ + ∫⁻ y, part rate A N y ∂jump rate s := by
  unfold part
  rw [sum_range_succ', add_comm, lintegral_finsetSum _ fun n _ => measurable_of_countable _]
  congr 1
  · exact Set.indicator_of_mem (s := Aᶜ) hs _
  · refine sum_congr rfl fun n _ => ?_
    rw [Set.indicator_of_mem (s := Aᶜ) hs, Function.iterate_succ_apply']
    rfl

omit [DiscreteMeasurableSpace S] [Countable S] in
theorem part_mono (N : ℕ) (s : S) : part rate A N s ≤ part rate A (N + 1) s := by
  unfold part
  rw [sum_range_succ]
  exact le_self_add

theorem mean_spent_eq_iSup (hr : ∀ s, rate s Set.univ ≠ ∞) :
    ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ = ⨆ N, part rate A N s₀ := by
  rw [mean_spent hr, ENNReal.tsum_eq_iSup_nat]
  rfl

theorem mean_spent_of_mem (hr : ∀ s, rate s Set.univ ≠ ∞) (hs : s₀ ∈ A) :
    ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ = 0 := by
  rw [mean_spent_eq_iSup hr]
  simp [part_of_mem hs]

theorem mean_spent_step (hr : ∀ s, rate s Set.univ ≠ ∞) (hs : s₀ ∉ A) :
    ∫⁻ ω, spent rate A ω ∂ctmc rate s₀ =
      (rate s₀ Set.univ)⁻¹ + ∫⁻ s, ∫⁻ ω, spent rate A ω ∂ctmc rate s ∂jump rate s₀ := by
  simp only [mean_spent hr]
  rw [tsum_eq_zero_add' CompleteLattice.summable, lintegral_tsum fun n =>
    (measurable_of_countable _).aemeasurable]
  congr 1
  · exact Set.indicator_of_mem (s := Aᶜ) hs _
  · refine tsum_congr fun n => ?_
    rw [Set.indicator_of_mem (s := Aᶜ) hs, Function.iterate_succ_apply']
    rfl

end Coal
