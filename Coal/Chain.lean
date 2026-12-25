import Mathlib

/-!
Finite Markov chains as probability measures on trajectories.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Coal

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]

open Classical in
/-- The transition laws `κ` as a kernel.  A state whose law is not a probability measure is frozen;
this never happens in the chains used here. -/
noncomputable def toKernel (κ : S → Measure S) : Kernel S S :=
  Kernel.ofFunOfCountable fun s => if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s

theorem toKernel_apply {κ : S → Measure S} (h : ∀ s, IsProbabilityMeasure (κ s)) (s : S) :
    toKernel κ s = κ s := by
  classical
  exact ite_eq_left (h s)

instance (κ : S → Measure S) : IsMarkovKernel (toKernel κ) := by
  classical
  refine ⟨fun s => ?_⟩
  change IsProbabilityMeasure (if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s)
  split_ifs with h
  · exact h
  · infer_instance

/-- The law of the trajectory `ω 0, ω 1, ω 2, …` of the Markov chain with transition laws `κ`
that starts in the state `s₀`. -/
noncomputable def chain (κ : S → Measure S) (s₀ : S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) fun n =>
    (toKernel κ).comap (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

variable {κ : S → Measure S} {s₀ : S}

instance : IsProbabilityMeasure (chain κ s₀) := by
  unfold chain
  infer_instance

/-- **The Markov property.** -/
theorem lintegral_chain_succ (hκ : ∀ s, IsProbabilityMeasure (κ s)) (t : ℕ)
    {F : ((i : Iic t) → S) → ℝ≥0∞} (hF : Measurable F) (g : S → ℝ≥0∞) :
    ∫⁻ ω, F (fun i => ω i) * g (ω (t + 1)) ∂chain κ s₀ =
      ∫⁻ ω, F (fun i => ω i) * ∫⁻ y, g y ∂κ (ω t) ∂chain κ s₀ := by
  have hg : Measurable g := measurable_of_countable g
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S)
    (μ₀ := Measure.dirac s₀) (κ := fun n => (toKernel κ).comap
      (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) (a := t)
  have hG : Measurable fun p : ((i : Iic t) → S) × S => F p.1 * g p.2 := by fun_prop
  have h2 := congrArg (fun m => ∫⁻ p, F p.1 * g p.2 ∂m) h
  beta_reduce at h2
  rw [Measure.lintegral_compProd hG, lintegral_map hG (by fun_prop),
    lintegral_map (Measurable.lintegral_kernel_prod_right' hG) (by fun_prop)] at h2
  change _ = ∫⁻ ω, F (fun i => ω i) * g (ω (t + 1)) ∂chain κ s₀ at h2
  rw [← h2]
  refine lintegral_congr fun ω => ?_
  rw [Kernel.comap_apply, toKernel_apply hκ]
  change ∫⁻ b, F (fun i => ω i) * g b ∂κ (ω t) = _
  exact lintegral_const_mul _ hg

theorem lintegral_chain_zero (f : S → ℝ≥0∞) : ∫⁻ ω, f (ω 0) ∂chain κ s₀ = f s₀ := by
  have hf : Measurable f := measurable_of_countable f
  have hf0 : Measurable fun ω : ℕ → S => f (ω 0) := hf.comp (measurable_pi_apply 0)
  have hf1 : Measurable fun h : (i : Iic 0) → S => f (h ⟨0, mem_Iic.2 le_rfl⟩) :=
    hf.comp (measurable_pi_apply _)
  rw [← lintegral_dirac' s₀ hf]
  unfold chain Kernel.trajMeasure
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf0.aemeasurable,
    lintegral_map (Measurable.lintegral_kernel hf0) (MeasurableEquiv.measurable _)]
  refine lintegral_congr fun s => ?_
  have h2 : ∀ m : Measure (ℕ → S), ∫⁻ ω, f (ω 0) ∂m =
      ∫⁻ h, f (h ⟨0, mem_Iic.2 le_rfl⟩) ∂(m.map (Preorder.frestrictLe (π := fun _ => S) 0)) := by
    intro m
    rw [lintegral_map hf1 (by fun_prop)]
    rfl
  rw [h2, Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    lintegral_dirac' _ hf1]
  rfl

/-! ### Before a set is entered -/

/-- `1` if the first `n + 1` states are outside `A`, and `0` otherwise. -/
noncomputable def before (A : Set S) (n : ℕ) (ω : ℕ → S) : ℝ≥0∞ :=
  {ω : ℕ → S | ∀ k ≤ n, ω k ∉ A}.indicator 1 ω

/-- The same as a function of the first `n + 1` states only. -/
noncomputable def beforeF (A : Set S) (n : ℕ) (h : (i : Iic n) → S) : ℝ≥0∞ :=
  {h : (i : Iic n) → S | ∀ i, h i ∉ A}.indicator 1 h

omit [Countable S] in
theorem measurable_beforeF (A : Set S) (n : ℕ) : Measurable (beforeF A n) := by
  refine measurable_one.indicator ?_
  have : {h : (i : Iic n) → S | ∀ i, h i ∉ A} = ⋂ i, {h | h i ∈ Aᶜ} := by
    ext h
    simp
  rw [this]
  exact .iInter fun i => (measurable_pi_apply i) (.of_discrete)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S] in
theorem beforeF_eq (A : Set S) (n : ℕ) (ω : ℕ → S) : beforeF A n (fun i => ω i) = before A n ω := by
  have e : (∀ i : Iic n, ω i ∉ A) ↔ ∀ k ≤ n, ω k ∉ A :=
    ⟨fun h k hk => h ⟨k, mem_Iic.2 hk⟩, fun h i => h i (mem_Iic.1 i.2)⟩
  unfold beforeF before
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases h : ∀ i : Iic n, ω i ∉ A
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.2 h')]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S] in
theorem before_succ (A : Set S) (n : ℕ) (ω : ℕ → S) (g : S → ℝ≥0∞) :
    before A (n + 1) ω * g (ω (n + 1)) = before A n ω * Aᶜ.indicator g (ω (n + 1)) := by
  classical
  have e : (∀ k ≤ n + 1, ω k ∉ A) ↔ (∀ k ≤ n, ω k ∉ A) ∧ ω (n + 1) ∉ A := by
    constructor
    · exact fun h => ⟨fun k hk => h k (hk.trans (Nat.le_succ n)), h _ le_rfl⟩
    · rintro ⟨h2, h3⟩ k hk
      rcases Nat.lt_or_ge n k with h4 | h4
      · rwa [show k = n + 1 by omega]
      · exact h2 k h4
  unfold before
  simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_compl_iff, Pi.one_apply, e]
  by_cases h2 : ∀ k ≤ n, ω k ∉ A <;> by_cases h3 : ω (n + 1) ∉ A <;> simp [h2, h3]

/-- One step of the chain on functions that are set to `0` on `A`. -/
noncomputable def killed (κ : S → Measure S) (A : Set S) (g : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∫⁻ y, Aᶜ.indicator g y ∂κ s

theorem lintegral_before (hκ : ∀ s, IsProbabilityMeasure (κ s)) (A : Set S) (n : ℕ)
    (g : S → ℝ≥0∞) : ∫⁻ ω, before A n ω * g (ω n) ∂chain κ s₀ =
      Aᶜ.indicator ((killed κ A)^[n] g) s₀ := by
  classical
  induction n generalizing g with
  | zero =>
    rw [← lintegral_chain_zero (κ := κ) (s₀ := s₀) (Aᶜ.indicator ((killed κ A)^[0] g))]
    refine lintegral_congr fun ω => ?_
    unfold before
    by_cases h : ω 0 ∈ A <;> simp [Set.indicator, h]
  | succ n ih =>
    have h1 : ∀ ω : ℕ → S, before A (n + 1) ω * g (ω (n + 1)) =
        beforeF A n (fun i => ω i) * Aᶜ.indicator g (ω (n + 1)) := fun ω => by
      rw [before_succ, beforeF_eq]
    rw [lintegral_congr h1, lintegral_chain_succ hκ n (measurable_beforeF A n),
      Function.iterate_succ_apply, ← ih]
    simp only [beforeF_eq]
    rfl

end Coal
