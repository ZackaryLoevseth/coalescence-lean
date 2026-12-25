import Coal.Main
import Coal.Process

/-!
The result for the random processes themselves.
-/

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

omit [DecidableEq V] in
instance : DiscreteMeasurableSpace (Finset V) := by
  have h1 : MeasurableSingletonClass (Finset V) := ⟨fun A => by
    classical
    have : ({A} : Set (Finset V)) = ⋂ v, {B | v ∈ B ↔ v ∈ A} := by
      ext B
      simp [Finset.ext_iff]
    rw [this]
    refine .iInter fun v => ?_
    by_cases hv : v ∈ A
    · simpa [hv] using measurableSet_mem_finset v
    · simpa [hv] using measurableSet_notMem_finset v⟩
  infer_instance

/-! ### Statement -/

/-- One walker: it jumps from `x` to `y` at rate `q x y`. -/
noncomputable def walkRate (C : Rev V) (x : V) : Measure V :=
  ∑ y, ENNReal.ofReal (C.q x y) • Measure.dirac y

/-- Merging walkers, `A` the set of occupied places.  Each walker moves independently of the others:
the one at `v` jumps to `y` at rate `q v y`.  If there is a walker at `y` already, the two merge. -/
noncomputable def mergeRate (C : Rev V) (A : Finset V) : Measure (Finset V) :=
  ∑ v ∈ A, ∑ y, ENNReal.ofReal (C.q v y) • Measure.dirac (insert y (A.erase v))

/-- **Kemeny's constant**: the mean time that one walker needs to go from a random place to an
independent random place, both chosen from the reversible law. -/
noncomputable def kemenyTime (C : Rev V) : ℝ≥0∞ :=
  ∑ x, ∑ z, ENNReal.ofReal (C.pi x * C.pi z) * meanHit (walkRate C) {z} x

/-- **The mean coalescence time**: the mean time until merging walkers, one at each place of `A` at
the start, have become one walker. -/
noncomputable def mergeTime (C : Rev V) (A : Finset V) : ℝ≥0∞ :=
  meanHit (mergeRate C) {B | B.card ≤ 1} A

/-! ### The rates -/

variable (C : Rev V)

theorem lintegral_walkRate (x : V) (f : V → ℝ≥0∞) :
    ∫⁻ y, f y ∂walkRate C x = ∑ y, ENNReal.ofReal (C.q x y) * f y := by
  unfold walkRate
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun y _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem lintegral_mergeRate (A : Finset V) (f : Finset V → ℝ≥0∞) :
    ∫⁻ B, f B ∂mergeRate C A = ∑ v ∈ A, ∑ y, ENNReal.ofReal (C.q v y) * f (Rev.mv v y A) := by
  unfold mergeRate
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun v hv => ?_
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun y _ => ?_
  have h1 : insert y (A.erase v) = Rev.mv v y A := by
    unfold Rev.mv
    rw [← insert_erase hv, image_insert, update_self, erase_insert (notMem_erase v A)]
    congr 1
    conv_lhs => rw [← image_id (s := A.erase v)]
    exact image_congr fun a ha => (update_of_ne (ne_of_mem_erase ha) _ _).symm
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, h1]

theorem walkRate_univ (x : V) : walkRate C x Set.univ = ENNReal.ofReal (C.out x) := by
  have h := lintegral_walkRate C x fun _ => 1
  rw [lintegral_one] at h
  rw [h]
  unfold Rev.out
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => C.q_nonneg x y]
  simp

theorem mergeRate_univ (A : Finset V) :
    mergeRate C A Set.univ = ENNReal.ofReal (∑ v ∈ A, C.out v) := by
  have h := lintegral_mergeRate C A fun _ => 1
  rw [lintegral_one] at h
  rw [h, ENNReal.ofReal_sum_of_nonneg fun v _ => Rev.out_nonneg v]
  refine sum_congr rfl fun v _ => ?_
  unfold Rev.out
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => C.q_nonneg v y]
  simp

/-- The mean over the next state, times the total rate. -/
theorem lintegral_jump {S : Type*} [MeasurableSpace S] {rate : S → Measure S} {s : S}
    (h : rate s Set.univ ≠ 0) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂jump rate s = (rate s Set.univ)⁻¹ * ∫⁻ y, f y ∂rate s := by
  unfold jump
  rw [ite_eq_right h, lintegral_smul_measure, smul_eq_mul]

/-! ### Finite mean hitting times solve the first-step equations -/

/-- The mean time spent before `z`, started at `x`. -/
noncomputable def before₁ (x z : V) : ℝ≥0∞ := ∫⁻ ω, spent (walkRate C) {z} ω ∂ctmc (walkRate C) x

theorem walk_ne_top (x : V) : walkRate C x Set.univ ≠ ∞ := by
  rw [walkRate_univ]
  exact ENNReal.ofReal_ne_top

theorem merge_ne_top (A : Finset V) : mergeRate C A Set.univ ≠ ∞ := by
  rw [mergeRate_univ]
  exact ENNReal.ofReal_ne_top

variable {C}

theorem out_pos (hfin : ∀ x z, before₁ C x z ≠ ∞) {x z : V} (hxz : x ≠ z) : 0 < C.out x := by
  have h1 := mean_spent_step (rate := walkRate C) (A := {z}) (s₀ := x) (walk_ne_top C) hxz
  by_contra h
  have h2 : C.out x = 0 := le_antisymm (not_lt.1 h) (Rev.out_nonneg x)
  apply hfin x z
  unfold before₁
  rw [h1, walkRate_univ, h2, ENNReal.ofReal_zero, ENNReal.inv_zero, top_add]

theorem isHit (hfin : ∀ x z, before₁ C x z ≠ ∞) : C.IsHit fun x z => (before₁ C x z).toReal := by
  refine ⟨fun z => ?_, fun x z hxz => ?_⟩
  · unfold before₁
    rw [mean_spent_of_mem (walk_ne_top C) (Set.mem_singleton z), ENNReal.toReal_zero]
  · have h0 := out_pos hfin hxz
    have hne : walkRate C x Set.univ ≠ 0 := by
      rw [walkRate_univ]
      exact (ENNReal.ofReal_pos.2 h0).ne'
    have h1 : before₁ C x z = (ENNReal.ofReal (C.out x))⁻¹ + (ENNReal.ofReal (C.out x))⁻¹ *
        ∑ y, ENNReal.ofReal (C.q x y) * before₁ C y z := by
      have h2 := mean_spent_step (rate := walkRate C) (A := {z}) (s₀ := x) (walk_ne_top C) hxz
      rw [lintegral_jump hne, lintegral_walkRate, walkRate_univ] at h2
      exact h2
    have h2 := congrArg ENNReal.toReal h1
    have h3 : ∑ y, ENNReal.ofReal (C.q x y) * before₁ C y z ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y z)
    have h4 : (ENNReal.ofReal (C.out x))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h0).ne'
    rw [ENNReal.toReal_add h4 (ENNReal.mul_ne_top h4 h3), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal h0.le, ENNReal.toReal_sum fun y _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y z)] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (C.q_nonneg x _)] at h2
    have h5 : C.L (fun y => (before₁ C y z).toReal) x = C.out x * (before₁ C x z).toReal -
        ∑ y, C.q x y * (before₁ C y z).toReal := by
      unfold Rev.L Rev.out
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [h5, h2]
    field_simp
    ring

/-! ### Merging walkers -/

theorem part_ne_top (hfin : ∀ x z, before₁ C x z ≠ ∞) (N : ℕ) (A : Finset V) :
    part (mergeRate C) {B | B.card ≤ 1} N A ≠ ∞ ∧ (1 < A.card → 0 < ∑ v ∈ A, C.out v) := by
  have hpos : 1 < A.card → 0 < ∑ v ∈ A, C.out v := by
    intro hA
    obtain ⟨v, hv, z, -, hvz⟩ := one_lt_card.1 hA
    exact sum_pos' (fun v _ => Rev.out_nonneg v) ⟨v, hv, out_pos hfin hvz⟩
  refine ⟨?_, hpos⟩
  clear hpos
  induction N generalizing A with
  | zero =>
    rw [part_zero]
    exact ENNReal.zero_ne_top
  | succ N ih =>
    by_cases hA : A.card ≤ 1
    · rw [part_of_mem hA]
      exact ENNReal.zero_ne_top
    · have hpos : 0 < ∑ v ∈ A, C.out v := by
        obtain ⟨v, hv, z, -, hvz⟩ := one_lt_card.1 (not_le.1 hA)
        exact sum_pos' (fun v _ => Rev.out_nonneg v) ⟨v, hv, out_pos hfin hvz⟩
      have hne : mergeRate C A Set.univ ≠ 0 := by
        rw [mergeRate_univ]
        exact (ENNReal.ofReal_pos.2 hpos).ne'
      rw [part_succ hA, lintegral_jump hne, lintegral_mergeRate]
      have h4 : (mergeRate C A Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hne
      exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.mul_ne_top h4 (ENNReal.sum_ne_top.2 fun v _ =>
        ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih _))⟩

theorem subCoal (hfin : ∀ x z, before₁ C x z ≠ ∞) (N : ℕ) :
    C.SubCoal fun A => (part (mergeRate C) {B | B.card ≤ 1} N A).toReal := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [part_of_mem (A := {B : Finset V | B.card ≤ 1}) hA, ENNReal.toReal_zero]
  · have hfin' := fun B => (part_ne_top hfin N B).1
    have hpos := (part_ne_top hfin N A).2 hA
    have hne : mergeRate C A Set.univ ≠ 0 := by
      rw [mergeRate_univ]
      exact (ENNReal.ofReal_pos.2 hpos).ne'
    have hA' : A ∉ {B : Finset V | B.card ≤ 1} := not_le.2 hA
    have h1 := part_mono (rate := mergeRate C) (A := {B | B.card ≤ 1}) N A
    rw [part_succ hA', lintegral_jump hne, lintegral_mergeRate, mergeRate_univ] at h1
    set p := fun B => part (mergeRate C) {B | B.card ≤ 1} N B with hp
    have h3 : ∀ v ∈ A, ∑ y, ENNReal.ofReal (C.q v y) * p (Rev.mv v y A) ≠ ∞ := fun v _ =>
      ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' _)
    have h4 : (ENNReal.ofReal (∑ v ∈ A, C.out v))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne'
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4, ENNReal.mul_ne_top h4
      (ENNReal.sum_ne_top.2 h3)⟩) h1
    rw [ENNReal.toReal_add h4 (ENNReal.mul_ne_top h4 (ENNReal.sum_ne_top.2 h3)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_sum h3] at h5
    have h6 : ∀ v ∈ A, (∑ y, ENNReal.ofReal (C.q v y) * p (Rev.mv v y A)).toReal =
        ∑ y, C.q v y * (p (Rev.mv v y A)).toReal := by
      intro v _
      rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' _)]
      exact sum_congr rfl fun y _ => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (C.q_nonneg v y)]
    rw [sum_congr rfl h6] at h5
    have h7 : ∑ v ∈ A, ∑ y, C.q v y * ((p A).toReal - (p (Rev.mv v y A)).toReal) =
        (∑ v ∈ A, C.out v) * (p A).toReal -
          ∑ v ∈ A, ∑ y, C.q v y * (p (Rev.mv v y A)).toReal := by
      unfold Rev.out
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    change ∑ v ∈ A, ∑ y, C.q v y * ((p A).toReal - (p (Rev.mv v y A)).toReal) ≤ 1
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left h5 hpos.le
    have h9 : (∑ v ∈ A, C.out v) * ((∑ v ∈ A, C.out v)⁻¹ + (∑ v ∈ A, C.out v)⁻¹ *
        ∑ v ∈ A, ∑ y, C.q v y * (p (Rev.mv v y A)).toReal) =
        1 + ∑ v ∈ A, ∑ y, C.q v y * (p (Rev.mv v y A)).toReal := by
      field_simp
    linarith

/-! ### The theorem -/

/-- **Theorem.**  For every finite reversible Markov chain in continuous time, the mean time until
merging walkers, started from any set of places, have become one walker is at most `50` times
Kemeny's constant. -/
theorem mergeTime_le (C : Rev V) (A : Finset V) : mergeTime C A ≤ 50 * kemenyTime C := by
  -- Kemeny's constant with "time spent before `z`" in place of "time of entry into `z`"
  set K : ℝ≥0∞ := ∑ x, ∑ z, ENNReal.ofReal (C.pi x * C.pi z) * before₁ C x z with hK
  have hKle : K ≤ kemenyTime C := sum_le_sum fun x _ => sum_le_sum fun z _ =>
    mul_le_mul_right (mean_spent_le (walk_ne_top C)) _
  refine le_trans ?_ (mul_le_mul_right hKle 50)
  by_cases hKtop : K = ∞
  · rw [hKtop, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hfin : ∀ x z, before₁ C x z ≠ ∞ := by
    intro x z h
    apply hKtop
    rw [hK, ENNReal.sum_eq_top]
    refine ⟨x, mem_univ x, ENNReal.sum_eq_top.2 ⟨z, mem_univ z, ?_⟩⟩
    rw [h, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (mul_pos (C.pi_pos x) (C.pi_pos z))).ne'
  have hKreal : C.kemeny (fun x z => (before₁ C x z).toReal) = K.toReal := by
    have h1 : ∀ x z, ENNReal.ofReal (C.pi x * C.pi z) * before₁ C x z ≠ ∞ := fun x z =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x z)
    rw [hK, ENNReal.toReal_sum fun x _ => ENNReal.sum_ne_top.2 fun z _ => h1 x z]
    unfold Rev.kemeny
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_sum fun z _ => h1 x z]
    refine sum_congr rfl fun z _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos (C.pi_pos x) (C.pi_pos z)).le]
  have hpart : ∀ N, part (mergeRate C) {B | B.card ≤ 1} N A ≤ 50 * K := by
    intro N
    have h1 := Rev.coalescence_le (isHit hfin) (subCoal hfin N) A
    rw [hKreal] at h1
    rw [← ENNReal.ofReal_toReal (part_ne_top hfin N A).1, ← ENNReal.ofReal_toReal hKtop]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hle : ∫⁻ ω, spent (mergeRate C) {B | B.card ≤ 1} ω ∂ctmc (mergeRate C) A ≤ 50 * K := by
    rw [mean_spent_eq_iSup (merge_ne_top C)]
    exact iSup_le hpart
  unfold mergeTime
  rw [meanHit_eq (merge_ne_top C) (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hKtop) hle)]
  exact hle

end Coal
