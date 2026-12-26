module

public import Coal.Commute

/-!
Lower bounds for mean times, and the complete graph.  A bounded function that vanishes on `A`, and
that decreases at rate at most `1` in the mean outside `A`, is a lower bound for the mean time of
entry into `A`.  For the complete graph this gives the mean coalescence time exactly, and it shows
how far the constant in the main theorem is from the truth.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped ENNReal

namespace Coal

section General

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : S → Measure S}
  {rate : S → Measure S} {A : Set S}

/-- If `F` is bounded, vanishes on `A`, and decreases by at most `1` in the mean in every step
outside `A`, then it is at most the mean number of steps until the chain is in `A`. -/
theorem le_meanSteps [Countable S] (hκ : ∀ s, IsProbabilityMeasure (κ s)) {F : S → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hb : ∀ s, F s ≤ c) (h0 : ∀ s ∈ A, F s = 0)
    (hF : ∀ s ∉ A, F s ≤ 1 + ∫⁻ y, F y ∂κ s) (s : S) : F s ≤ meanSteps κ A s := by
  have key : ∀ N s, F s ≤ tally κ A N s + c * Aᶜ.indicator ((killed κ A)^[N] fun _ => 1) s := by
    intro N
    induction N with
    | zero =>
      intro s
      by_cases hs : s ∈ A
      · rw [h0 s hs]
        exact zero_le
      · rw [tally_zero, zero_add, Set.indicator_of_mem (s := Aᶜ) hs, iterate_zero_apply, mul_one]
        exact hb s
    | succ N ih =>
      intro s
      by_cases hs : s ∈ A
      · rw [h0 s hs]
        exact zero_le
      · refine (hF s hs).trans ?_
        rw [tally_succ hs, Set.indicator_of_mem (s := Aᶜ) hs, iterate_succ_apply', add_assoc]
        refine add_le_add_right ((lintegral_mono ih).trans (le_of_eq ?_)) 1
        rw [lintegral_add_left (measurable_of_countable _),
          lintegral_const_mul _ (measurable_of_countable _)]
        rfl
  by_cases h : meanSteps κ A s = ∞
  · rw [h]
    exact le_top
  have h1 : Tendsto (fun N => Aᶜ.indicator ((killed κ A)^[N] fun _ => 1) s) atTop (𝓝 0) := by
    have h2 : ∑' N, Aᶜ.indicator ((killed κ A)^[N] fun _ => 1) s = meanSteps κ A s := by
      rw [meanSteps_eq_iSup hκ, ENNReal.tsum_eq_iSup_nat]
      rfl
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (h2 ▸ h)
  have h2 : Tendsto (fun N => meanSteps κ A s + c * Aᶜ.indicator ((killed κ A)^[N] fun _ => 1) s)
      atTop (𝓝 (meanSteps κ A s + c * 0)) :=
    (ENNReal.Tendsto.const_mul h1 (.inr hc)).const_add _
  rw [mul_zero, add_zero] at h2
  refine ge_of_tendsto' h2 fun N => (key N s).trans (add_le_add_left ?_ _)
  rw [meanSteps_eq_iSup hκ]
  exact le_iSup (fun N => tally κ A N s) N

/-- If `F` is finite, vanishes on `A`, and decreases at rate at most `1` in the mean outside `A`,
then it is at most the mean time of entry. -/
theorem le_meanHit [Finite S] (hr : ∀ s, rate s Set.univ ≠ ∞) {F : S → ℝ≥0∞} (hft : ∀ s, F s ≠ ∞)
    (h0 : ∀ s ∈ A, F s = 0) (hF : ∀ s ∉ A, rate s Set.univ * F s ≤ 1 + ∫⁻ y, F y ∂rate s) (s : S) :
    F s ≤ meanHit rate A s := by
  classical
  have := Fintype.ofFinite S
  have hRt : ∑ s, rate s Set.univ ≠ ∞ := ENNReal.sum_ne_top.2 fun s _ => hr s
  set δ : ℝ≥0∞ := (1 + ∑ s, rate s Set.univ)⁻¹ with hδd
  have hδ0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hRt⟩)
  have hδ1 : δ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
  have hδ : ∀ s, δ * rate s Set.univ ≤ 1 := by
    intro s
    rw [hδd, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact (single_le_sum (f := fun s => rate s Set.univ) (fun _ _ => zero_le) (mem_univ s)).trans
      le_add_self
  have h4 : δ * δ⁻¹ = 1 := ENNReal.mul_inv_cancel hδ0 hδ1
  have h1 : δ⁻¹ * F s ≤ meanSteps (unif δ rate) A s := by
    refine le_meanSteps (F := fun s => δ⁻¹ * F s) (c := ∑ s, δ⁻¹ * F s) (unif_prob hδ)
      (ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hδ0) (hft s))
      (fun s => single_le_sum (f := fun s => δ⁻¹ * F s) (fun _ _ => zero_le) (mem_univ s))
      (fun s hs => by rw [h0 s hs, mul_zero]) (fun s hs => ?_) s
    rw [lintegral_unif, lintegral_const_mul _ (measurable_of_countable _)]
    have h3 : (1 - δ * rate s Set.univ) * (δ⁻¹ * F s) + δ * rate s Set.univ * (δ⁻¹ * F s) =
        δ⁻¹ * F s := by rw [← add_mul, tsub_add_cancel_of_le (hδ s), one_mul]
    calc δ⁻¹ * F s = (1 - δ * rate s Set.univ) * (δ⁻¹ * F s) +
            (δ * δ⁻¹) * (rate s Set.univ * F s) := by
          nth_rewrite 1 [← h3]
          congr 1
          ring
      _ ≤ (1 - δ * rate s Set.univ) * (δ⁻¹ * F s) + (1 + ∫⁻ y, F y ∂rate s) := by
          rw [h4, one_mul]
          exact add_le_add_right (hF s hs) _
      _ = 1 + ((1 - δ * rate s Set.univ) * (δ⁻¹ * F s) + δ * (δ⁻¹ * ∫⁻ y, F y ∂rate s)) := by
          rw [← mul_assoc δ, h4, one_mul]
          ring
  rw [meanHit_eq_unif hδ0 hδ1 hδ]
  calc F s = δ * (δ⁻¹ * F s) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ _ := mul_le_mul_right h1 δ

end General

/-! ### The complete graph -/

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem mv_eq_insert {A : Finset V} {v : V} (hv : v ∈ A) (y : V) :
    Rev.mv v y A = insert y (A.erase v) := by
  unfold Rev.mv
  rw [← insert_erase hv, image_insert, update_self, erase_insert (notMem_erase v A)]
  congr 1
  conv_rhs => rw [← image_id (s := A.erase v)]
  exact image_congr fun a ha => update_of_ne (ne_of_mem_erase ha) _ _

omit [DecidableEq V] in
theorem one_lt_card_real [Nontrivial V] : (1 : ℝ) < Fintype.card V := by
  exact_mod_cast Fintype.one_lt_card

variable (V) in
/-- The walk on the complete graph: at rate `1` it jumps to a uniformly random other place. -/
noncomputable def complete [Nontrivial V] : Rev V where
  pi _ := (Fintype.card V : ℝ)⁻¹
  q x y := if x = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹
  pi_pos _ := inv_pos.2 (by linarith [one_lt_card_real (V := V)])
  pi_sum := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by linarith [one_lt_card_real (V := V)])
  q_nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (by linarith [one_lt_card_real (V := V)])
  rev x y := by simp only [eq_comm]

omit [DecidableEq V] in
/-- A chain is determined by its law and its rates. -/
theorem Rev.ext' {C C' : Rev V} (h1 : C.pi = C'.pi) (h2 : C.q = C'.q) : C = C' := by
  cases C
  cases C'
  subst h1 h2
  rfl

/-- A chain with these rates is the walk on the complete graph: its reversible law is uniform. -/
theorem eq_complete [Nontrivial V] {C : Rev V}
    (hC : ∀ x y, C.q x y = if x = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) : C = complete V := by
  have hn := one_lt_card_real (V := V)
  have h1 : ∀ x y, C.pi x = C.pi y := by
    intro x y
    by_cases h : x = y
    · rw [h]
    have h2 := C.rev x y
    rw [hC, hC, ite_eq_right h, ite_eq_right (Ne.symm h)] at h2
    exact mul_right_cancel₀ (inv_ne_zero (by linarith)) h2
  refine Rev.ext' (funext fun x => ?_) (funext fun x => funext fun y => hC x y)
  have h2 := C.pi_sum
  rw [sum_congr rfl fun y _ => h1 y x, sum_const, card_univ, nsmul_eq_mul] at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- The mean time until `k` walkers on the complete graph have become one walker. -/
noncomputable def waitK (n : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else (n - 1) * (1 - (k : ℝ)⁻¹)

variable [Nontrivial V]

theorem complete_isHit : (complete V).IsHit fun x y => if x = y then 0 else (Fintype.card V : ℝ) - 1 := by
  have hn := one_lt_card_real (V := V)
  refine ⟨fun z => by simp, fun x z hxz => ?_⟩
  unfold Rev.L
  rw [sum_eq_single z]
  · change (if x = z then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) *
      ((if x = z then 0 else (Fintype.card V : ℝ) - 1) - if z = z then 0 else _) = 1
    rw [ite_eq_right hxz, ite_eq_right hxz, ite_eq_left rfl, sub_zero]
    exact inv_mul_cancel₀ (by linarith)
  · intro y _ hy
    by_cases hxy : x = y
    · subst hxy
      simp
    · beta_reduce
      rw [ite_eq_right hxz, ite_eq_right hy, sub_self, mul_zero]
  · simp

theorem complete_irreducible : (complete V).Irreducible := by
  intro x y
  by_cases h : x = y
  · rw [h]
  · refine .single ?_
    change 0 < if x = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹
    rw [ite_eq_right h]
    exact inv_pos.2 (by linarith [one_lt_card_real (V := V)])

theorem complete_out (v : V) : (complete V).out v = 1 := by
  have hn := one_lt_card_real (V := V)
  unfold Rev.out
  change ∑ y, (if v = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) = 1
  rw [← add_sum_erase _ _ (mem_univ v), ite_eq_left rfl, zero_add,
    sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy).symm, sum_const, card_erase_of_mem
    (mem_univ v), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact mul_inv_cancel₀ (by linarith)

/-- The first-step equation for the number of walkers. -/
theorem complete_step {A : Finset V} (hA : 1 < #A) :
    ∑ v ∈ A, ∑ y, (complete V).q v y * waitK (Fintype.card V) #(Rev.mv v y A) =
      #A * waitK (Fintype.card V) #A - 1 := by
  have hn := one_lt_card_real (V := V)
  set n : ℝ := (Fintype.card V : ℝ) with hnd
  have hk : (1 : ℝ) < #A := by exact_mod_cast hA
  have h1 : ∀ v ∈ A, ∑ y, (complete V).q v y * waitK n #(Rev.mv v y A) =
      (n - 1)⁻¹ * (((#A : ℝ) - 1) * waitK n (#A - 1) + (n - #A) * waitK n #A) := by
    intro v hv
    have hq : ∀ y, y ≠ v → (complete V).q v y = (n - 1)⁻¹ := fun y hy => by
      change (if v = y then 0 else (n - 1)⁻¹) = _
      rw [ite_eq_right (Ne.symm hy)]
    have hqv : (complete V).q v v = 0 := by
      change (if v = v then 0 else (n - 1)⁻¹) = _
      rw [ite_eq_left rfl]
    have e1 : ∑ y ∈ A, (complete V).q v y * waitK n #(Rev.mv v y A) =
        ((#A : ℝ) - 1) * ((n - 1)⁻¹ * waitK n (#A - 1)) := by
      rw [← add_sum_erase _ _ hv, hqv, zero_mul, zero_add]
      have : ∀ y ∈ A.erase v, (complete V).q v y * waitK n #(Rev.mv v y A) =
          (n - 1)⁻¹ * waitK n (#A - 1) := by
        intro y hy
        rw [hq y (ne_of_mem_erase hy), mv_eq_insert hv, insert_eq_of_mem hy, card_erase_of_mem hv]
      rw [sum_congr rfl this, sum_const, card_erase_of_mem hv, nsmul_eq_mul, Nat.cast_sub hA.le,
        Nat.cast_one]
    have e2 : ∑ y ∈ Aᶜ, (complete V).q v y * waitK n #(Rev.mv v y A) =
        (n - #A) * ((n - 1)⁻¹ * waitK n #A) := by
      have : ∀ y ∈ Aᶜ, (complete V).q v y * waitK n #(Rev.mv v y A) = (n - 1)⁻¹ * waitK n #A := by
        intro y hy
        have hy' := mem_compl.1 hy
        rw [hq y fun h => hy' (h ▸ hv), mv_eq_insert hv, card_insert_of_notMem fun h =>
          hy' (mem_of_mem_erase h), card_erase_of_mem hv, Nat.sub_add_cancel hA.le]
      rw [sum_congr rfl this, sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub (card_le_univ A)]
    rw [← sum_add_sum_compl A, e1, e2]
    ring
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  unfold waitK
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_sub hA.le, Nat.cast_one]
  have h2 : (#A : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (#A : ℝ) ≠ 0 := by linarith
  have h4 : n - 1 ≠ 0 := by linarith
  field_simp
  ring

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The complete graph**: the mean time until merging walkers, one at each place of `A`, have
become one walker is `(n - 1) * (1 - 1 / #A)`. -/
theorem complete_mergeTime {A : Finset V} (hA : A.Nonempty) : mergeTime (complete V) A =
    ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * (1 - (#A : ℝ)⁻¹)) := by
  have hn := one_lt_card_real (V := V)
  have h0 : ∀ k : ℕ, 0 ≤ waitK (Fintype.card V) k := by
    intro k
    unfold waitK
    split_ifs with h
    · exact le_rfl
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      exact mul_nonneg (by linarith) (by linarith [inv_le_one_of_one_le₀ this])
  have key : ∀ B : Finset V, B ∉ {B : Finset V | #B ≤ 1} →
      1 + ∫⁻ D, ENNReal.ofReal (waitK (Fintype.card V) #D) ∂mergeRate (complete V) B =
        mergeRate (complete V) B Set.univ * ENNReal.ofReal (waitK (Fintype.card V) #B) := by
    intro B hB
    have hB' : 1 < #B := not_le.1 hB
    rw [lintegral_mergeRate, mergeRate_univ, sum_congr rfl fun v _ => complete_out v, sum_const,
      nsmul_eq_mul, mul_one, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have e : ∑ v ∈ B, ∑ y, ENNReal.ofReal ((complete V).q v y) *
        ENNReal.ofReal (waitK (Fintype.card V) #(Rev.mv v y B)) =
        ENNReal.ofReal (∑ v ∈ B, ∑ y, (complete V).q v y * waitK (Fintype.card V) #(Rev.mv v y B)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun y _ =>
        mul_nonneg ((complete V).q_nonneg v y) (h0 _)]
      refine sum_congr rfl fun v _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg ((complete V).q_nonneg v y) (h0 _)]
      exact sum_congr rfl fun y _ => (ENNReal.ofReal_mul ((complete V).q_nonneg v y)).symm
    have h1 : 0 ≤ ∑ v ∈ B, ∑ y, (complete V).q v y * waitK (Fintype.card V) #(Rev.mv v y B) :=
      sum_nonneg fun v _ => sum_nonneg fun y _ => mul_nonneg ((complete V).q_nonneg v y) (h0 _)
    rw [e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1, complete_step hB']
    congr 1
    ring
  have h1 : ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * (1 - (#A : ℝ)⁻¹)) =
      ENNReal.ofReal (waitK (Fintype.card V) #A) := by
    unfold waitK
    rw [ite_eq_right (card_pos.2 hA).ne']
  rw [h1]
  unfold mergeTime
  apply le_antisymm
  · exact meanHit_le (F := fun B => ENNReal.ofReal (waitK (Fintype.card V) #B)) (merge_ne_top _)
      (fun B hB _ => (key B hB).le) A
  · refine le_meanHit (F := fun B => ENNReal.ofReal (waitK (Fintype.card V) #B)) (merge_ne_top _)
      (fun _ => ENNReal.ofReal_ne_top) (fun B hB => ?_) (fun B hB => (key B hB).ge) A
    have hB' : #B ≤ 1 := hB
    unfold waitK
    split_ifs with h
    · exact ENNReal.ofReal_zero
    · rw [show #B = 1 by omega]
      simp

theorem complete_hitTime {x y : V} (h : x ≠ y) :
    hitTime (complete V) x y = ENNReal.ofReal ((Fintype.card V : ℝ) - 1) := by
  unfold hitTime
  rw [meanHit_walk complete_irreducible complete_isHit, ite_eq_right h]

theorem complete_maxHit :
    ⨆ x, ⨆ y, hitTime (complete V) x y = ENNReal.ofReal ((Fintype.card V : ℝ) - 1) := by
  apply le_antisymm
  · refine iSup₂_le fun x y => ?_
    by_cases h : x = y
    · subst h
      unfold hitTime
      rw [meanHit_walk complete_irreducible complete_isHit, ite_eq_left rfl, ENNReal.ofReal_zero]
      exact zero_le
    · exact (complete_hitTime h).le
  · obtain ⟨x, y, h⟩ := exists_pair_ne V
    exact (complete_hitTime h).ge.trans (le_iSup₂ (f := fun x y => hitTime (complete V) x y) x y)

theorem complete_commuteTime :
    commuteTime (complete V) = 2 * ENNReal.ofReal ((Fintype.card V : ℝ) - 1) := by
  apply le_antisymm
  · exact (commuteTime_le_hitTime _).trans (le_of_eq (by rw [complete_maxHit]))
  · obtain ⟨x, y, h⟩ := exists_pair_ne V
    refine le_trans (le_of_eq ?_) (hitTime_le_commuteTime (complete V) x y)
    rw [complete_hitTime h, complete_hitTime h.symm, two_mul]

/-- **How sharp the main theorem is.**  If the mean coalescence time is at most `c` times the largest
commute time for all finite irreducible reversible chains, then `c ≥ 1 / 2`. -/
theorem half_le_of_bound {c : ℝ} (hc : ∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
    mergeTime C univ ≤ ENNReal.ofReal c * commuteTime C) : 1 / 2 ≤ c := by
  have h1 : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ ≤ 2 * c := by
    intro n
    have h2 := hc n (complete (Fin (n + 2))) complete_irreducible
    rw [complete_mergeTime univ_nonempty, complete_commuteTime, card_univ, Fintype.card_fin] at h2
    push_cast at h2
    have hn : (0 : ℝ) < (n : ℝ) + 2 - 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc0 : 0 ≤ c := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, zero_mul, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h2
      have h3 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have := mul_pos hn (sub_pos.2 h3)
      linarith
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hc0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine le_of_mul_le_mul_left ?_ hn
    linarith
  have h2 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := le_of_tendsto' h2 h1
  linarith

/-- If the mean coalescence time is at most `c` times the largest mean hitting time for all finite
irreducible reversible chains, then `c ≥ 1`. -/
theorem one_le_of_bound {c : ℝ} (hc : ∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
    mergeTime C univ ≤ ENNReal.ofReal c * ⨆ x, ⨆ y, hitTime C x y) : 1 ≤ c := by
  have h1 : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ ≤ c := by
    intro n
    have h2 := hc n (complete (Fin (n + 2))) complete_irreducible
    rw [complete_mergeTime univ_nonempty, complete_maxHit, card_univ, Fintype.card_fin] at h2
    push_cast at h2
    have hn : (0 : ℝ) < (n : ℝ) + 2 - 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc0 : 0 ≤ c := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, zero_mul, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h2
      have h3 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have := mul_pos hn (sub_pos.2 h3)
      linarith
    rw [← ENNReal.ofReal_mul hc0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine le_of_mul_le_mul_left ?_ hn
    linarith
  have h2 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := le_of_tendsto' h2 h1
  linarith

end Coal
