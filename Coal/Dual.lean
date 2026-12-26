module

public import Coal.Voter
public import Coal.Finite

/-!
The voter model and merging walkers.  A step replaces the map `M` by `M ∘ g` for the voter model and
by `g ∘ M` for merging walkers, where `g` is the random map that sends one place `v` to a place `y`
and leaves the others where they are.  A product of independent maps with the same law has the same
law in both orders.  So the mean time to consensus, from different opinions everywhere, is the mean
time until walkers from every place have become one walker.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

/-! ### Sets that are never left -/

section Absorbing

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : S → Measure S} {A : Set S}

theorem killed_iterate (hA : ∀ s ∈ A, κ s Aᶜ = 0) (n : ℕ) :
    Aᶜ.indicator ((killed κ A)^[n] fun _ => 1) = (avg κ)^[n] (Aᶜ.indicator fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (avg κ), ← ih]
    funext s
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_notMem (s := Aᶜ) fun h => h hs]
      unfold avg
      rw [lintegral_indicator (.of_discrete), setLIntegral_measure_zero _ _ (hA s hs)]
    · rw [Set.indicator_of_mem (s := Aᶜ) hs, iterate_succ_apply']
      rfl

theorem meanSteps_eq_avg [Countable S] (hκ : ∀ s, IsProbabilityMeasure (κ s))
    (hA : ∀ s ∈ A, κ s Aᶜ = 0) (s : S) :
    meanSteps κ A s = ∑' n, (avg κ)^[n] (Aᶜ.indicator fun _ => 1) s := by
  rw [meanSteps_eq_iSup hκ, ENNReal.tsum_eq_iSup_nat]
  unfold tally
  simp only [killed_iterate hA]

end Absorbing

/-! ### Products of random maps in both orders -/

section Maps

variable {V ι : Type*} [Fintype ι] (c : ℝ≥0∞) (w : ι → ℝ≥0∞) (g : ι → V → V)

/-- A random map `g i` is put after `M`: this moves walkers. -/
noncomputable def after (φ : (V → V) → ℝ≥0∞) (M : V → V) : ℝ≥0∞ :=
  c * φ M + ∑ i, w i * φ (g i ∘ M)

/-- A random map `g i` is put before `M`: this changes opinions. -/
noncomputable def ahead (φ : (V → V) → ℝ≥0∞) (M : V → V) : ℝ≥0∞ :=
  c * φ M + ∑ i, w i * φ (M ∘ g i)

theorem after_apply (φ : (V → V) → ℝ≥0∞) (M : V → V) :
    after c w g φ M = c * φ M + ∑ i, w i * φ (g i ∘ M) := rfl

theorem after_ahead (φ : (V → V) → ℝ≥0∞) :
    after c w g (ahead c w g φ) = ahead c w g (after c w g φ) := by
  funext M
  unfold after ahead
  simp only [mul_add, mul_sum, sum_add_distrib]
  have h1 : ∑ i, ∑ j, w i * (w j * φ ((g i ∘ M) ∘ g j)) = ∑ i, ∑ j, w i * (w j * φ (g j ∘ M ∘ g i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [comp_assoc]
      ring
  have h2 : ∀ F : ι → ℝ≥0∞, ∑ i, w i * (c * F i) = ∑ i, c * (w i * F i) := fun F =>
    sum_congr rfl fun i _ => by ring
  rw [h1, h2, h2]
  ring

theorem after_iterate_ahead (n : ℕ) (φ : (V → V) → ℝ≥0∞) :
    after c w g ((ahead c w g)^[n] φ) = (ahead c w g)^[n] (after c w g φ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, after_ahead, ← iterate_succ_apply]

/-- **Both orders give the same mean**, for a product that starts with the identity. -/
theorem after_eq_ahead (n : ℕ) (φ : (V → V) → ℝ≥0∞) :
    (after c w g)^[n] φ id = (ahead c w g)^[n] φ id := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ih, ← after_iterate_ahead, iterate_succ_apply' (ahead c w g)]
    rfl

theorem ahead_mono (n : ℕ) {φ ψ : (V → V) → ℝ≥0∞} (h : ∀ M, φ M ≤ ψ M) (M : V → V) :
    (ahead c w g)^[n] φ M ≤ (ahead c w g)^[n] ψ M := by
  induction n generalizing M with
  | zero => exact h M
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact add_le_add (mul_le_mul_right (ih M) _)
      (sum_le_sum fun i _ => mul_le_mul_right (ih _) _)

end Maps

/-! ### The two processes -/

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The map that sends `v` to `y`. -/
def send (p : V × V) : V → V := update id p.1 p.2

/-- The weights of the maps in a step of length `δ`. -/
noncomputable def sendWt (C : Rev V) (δ : ℝ≥0∞) (p : V × V) : ℝ≥0∞ := δ * ENNReal.ofReal (C.q p.1 p.2)

variable (C : Rev V) {δ : ℝ≥0∞}

theorem avg_voter (f : (V → V) → ℝ≥0∞) : avg (unif δ (voterRate C)) f =
    ahead (1 - δ * ENNReal.ofReal (∑ v, C.out v)) (sendWt C δ) send f := by
  funext M
  unfold avg ahead sendWt send
  rw [lintegral_unif, voterRate_univ, lintegral_voterRate, Fintype.sum_prod_type, mul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc, comp_update, comp_id]

theorem avg_merge (hδ : δ * ENNReal.ofReal (∑ v, C.out v) ≤ 1) (f : Finset V → ℝ≥0∞) (B : Finset V) :
    avg (unif δ (mergeRate C)) f B = (1 - δ * ENNReal.ofReal (∑ v, C.out v)) * f B +
      ∑ v, ∑ y, δ * ENNReal.ofReal (C.q v y) * f (Rev.mv v y B) := by
  have ho : ∀ v, ENNReal.ofReal (C.out v) = ∑ y, ENNReal.ofReal (C.q v y) := fun v => by
    unfold Rev.out
    exact ENNReal.ofReal_sum_of_nonneg fun y _ => C.q_nonneg v y
  have hs : ∀ B : Finset V, ENNReal.ofReal (∑ v ∈ B, C.out v) = ∑ v ∈ B, ENNReal.ofReal (C.out v) :=
    fun B => ENNReal.ofReal_sum_of_nonneg fun v _ => Rev.out_nonneg v
  unfold avg
  rw [lintegral_unif, mergeRate_univ, lintegral_mergeRate, ← sum_add_sum_compl B fun v =>
    ∑ y, δ * ENNReal.ofReal (C.q v y) * f (Rev.mv v y B)]
  have h1 : ∑ v ∈ Bᶜ, ∑ y, δ * ENNReal.ofReal (C.q v y) * f (Rev.mv v y B) =
      δ * ENNReal.ofReal (∑ v ∈ Bᶜ, C.out v) * f B := by
    rw [hs, mul_sum, sum_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [ho, mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Rev.mv_of_notMem (mem_compl.1 hv)]
  have h2 : δ * ∑ v ∈ B, ∑ y, ENNReal.ofReal (C.q v y) * f (Rev.mv v y B) =
      ∑ v ∈ B, ∑ y, δ * ENNReal.ofReal (C.q v y) * f (Rev.mv v y B) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [mul_assoc]
  have h3 : δ * ENNReal.ofReal (∑ v, C.out v) =
      δ * ENNReal.ofReal (∑ v ∈ B, C.out v) + δ * ENNReal.ofReal (∑ v ∈ Bᶜ, C.out v) := by
    rw [hs, hs, hs, ← sum_add_sum_compl B, mul_add]
  have h4 : 1 - δ * ENNReal.ofReal (∑ v ∈ B, C.out v) = (1 - δ * ENNReal.ofReal (∑ v, C.out v)) +
      δ * ENNReal.ofReal (∑ v ∈ Bᶜ, C.out v) := by
    rw [h3] at hδ
    rw [h3, tsub_add_eq_tsub_tsub, tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hδ)) hδ)]
  rw [h1, h2, h4, add_mul]
  ring

theorem avg_merge_image (hδ : δ * ENNReal.ofReal (∑ v, C.out v) ≤ 1) (f : Finset V → ℝ≥0∞)
    (A : Finset V) (n : ℕ) (M : V → V) : (avg (unif δ (mergeRate C)))^[n] f (A.image M) =
      (after (1 - δ * ENNReal.ofReal (∑ v, C.out v)) (sendWt C δ) send)^[n]
        (fun M => f (A.image M)) M := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', avg_merge C hδ, after_apply, ← ih M,
      Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
    have e : Rev.mv v y (A.image M) = A.image (send (v, y) ∘ M) := by
      unfold Rev.mv send
      rw [image_image]
    rw [e, ih]
    rfl

omit [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- A step length that is small enough. -/
theorem exists_step : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ δ * ENNReal.ofReal (∑ v, C.out v) ≤ 1 := by
  refine ⟨(1 + ENNReal.ofReal (∑ v, C.out v))⁻¹, ENNReal.inv_ne_zero.2 (by simp),
    ENNReal.inv_ne_top.2 (by simp), ?_⟩
  rw [← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem consensus_iff (M : V → V) : M ∈ Consensus V V ↔ (univ.image M).card ≤ 1 := by
  rw [card_le_one]
  constructor
  · intro h a ha b hb
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := mem_image.1 hb
    exact h x y
  · exact fun h x y => h _ (mem_image_of_mem M (mem_univ x)) _ (mem_image_of_mem M (mem_univ y))

/-- Both mean times as sums over products of random maps. -/
theorem times_eq (hδ0 : δ ≠ 0) (hδ1 : δ ≠ ∞) (hδ : δ * ENNReal.ofReal (∑ v, C.out v) ≤ 1) :
    (∀ A : Finset V, mergeTime C A = δ * ∑' n,
      (ahead (1 - δ * ENNReal.ofReal (∑ v, C.out v)) (sendWt C δ) send)^[n]
        (fun M => {B : Finset V | B.card ≤ 1}ᶜ.indicator (fun _ => 1) (A.image M)) id) ∧
    consensusTime C (id : V → V) = δ * ∑' n,
      (ahead (1 - δ * ENNReal.ofReal (∑ v, C.out v)) (sendWt C δ) send)^[n]
        (fun M => {B : Finset V | B.card ≤ 1}ᶜ.indicator (fun _ => 1) (univ.image M)) id := by
  have hm : ∀ B, δ * mergeRate C B Set.univ ≤ 1 := by
    intro B
    refine le_trans (mul_le_mul_right ?_ δ) hδ
    rw [mergeRate_univ]
    exact ENNReal.ofReal_le_ofReal (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      fun v _ _ => Rev.out_nonneg v)
  have hv : ∀ ξ : V → V, δ * voterRate C ξ Set.univ ≤ 1 := fun ξ => by rwa [voterRate_univ]
  have habs : ∀ {S : Type _} [MeasurableSpace S] [DiscreteMeasurableSpace S] {rate : S → Measure S}
      {A : Set S} {s : S}, s ∈ A → rate s Aᶜ = 0 → unif δ rate s Aᶜ = 0 := by
    intro S _ _ rate A s hs h
    unfold unif
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, h, Measure.dirac_apply]
    simp [hs]
  constructor
  · intro A
    unfold mergeTime
    rw [meanHit_eq_unif hδ0 hδ1 hm, meanSteps_eq_avg (unif_prob hm)]
    · congr 1
      refine tsum_congr fun n => ?_
      rw [← after_eq_ahead, ← avg_merge_image C hδ, image_id]
    · intro B hB
      refine habs hB ?_
      have h := lintegral_mergeRate C B ({B : Finset V | B.card ≤ 1}ᶜ.indicator fun _ => 1)
      rw [lintegral_indicator (.of_discrete), setLIntegral_one] at h
      rw [h]
      refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      exact fun h' => h' ((Rev.card_mv_le v y B).trans hB)
  · unfold consensusTime
    rw [meanHit_eq_unif hδ0 hδ1 hv, meanSteps_eq_avg (unif_prob hv)]
    · congr 1
      refine tsum_congr fun n => ?_
      have e : (Consensus V V)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) =
          fun M => {B : Finset V | B.card ≤ 1}ᶜ.indicator (fun _ => 1) (univ.image M) := by
        funext M
        by_cases h : M ∈ Consensus V V
        · rw [Set.indicator_of_notMem (s := (Consensus V V)ᶜ) fun h' => h' h,
            Set.indicator_of_notMem (s := {B : Finset V | B.card ≤ 1}ᶜ)
              fun h' => h' ((consensus_iff M).1 h)]
        · rw [Set.indicator_of_mem (s := (Consensus V V)ᶜ) h, Set.indicator_of_mem]
          exact fun h' => h ((consensus_iff M).2 h')
      rw [e, show avg (unif δ (voterRate C)) = ahead (1 - δ * ENNReal.ofReal (∑ v, C.out v))
        (sendWt C δ) send from funext fun f => avg_voter C f]
    · intro ξ hξ
      refine habs hξ ?_
      have h := lintegral_voterRate C ξ ((Consensus V V)ᶜ.indicator fun _ => 1)
      rw [lintegral_indicator (.of_discrete), setLIntegral_one] at h
      rw [h]
      refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      refine fun h' => h' ?_
      rw [hξ y v, update_eq_self]
      exact hξ

/-- **The mean coalescence time is the mean consensus time** of the voter model that starts with a
different opinion at every place. -/
theorem mergeTime_eq_consensusTime : mergeTime C univ = consensusTime C (id : V → V) := by
  obtain ⟨δ, h0, h1, h⟩ := exists_step C
  have := times_eq C h0 h1 h
  rw [this.1, this.2]

/-- More walkers at the start do not make the mean time smaller. -/
theorem mergeTime_le_univ (A : Finset V) : mergeTime C A ≤ mergeTime C univ := by
  obtain ⟨δ, h0, h1, h⟩ := exists_step C
  have := (times_eq C h0 h1 h).1
  rw [this, this]
  refine mul_le_mul_right (tsum_le_tsum fun n => ahead_mono _ _ _ n (fun M => ?_) id) δ
  by_cases hA : (A.image M).card ≤ 1
  · rw [Set.indicator_of_notMem (s := {B : Finset V | B.card ≤ 1}ᶜ) fun h' => h' hA]
    exact zero_le
  · rw [Set.indicator_of_mem (s := {B : Finset V | B.card ≤ 1}ᶜ) hA, Set.indicator_of_mem]
    exact fun h' => hA ((card_le_card (image_subset_image (subset_univ A))).trans h')

end Coal
