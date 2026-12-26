module

public import Coal.Graph

/-!
**Two independent walks of a finite reversible chain meet within three times Kemeny's constant**, in
the mean, whatever their starting places are.  If one of them starts from the reversible law, `3 / 2`
of Kemeny's constant is enough, and if both do, one half of it.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The first-step equations for two walks -/

namespace Rev

/-- `M x y` solves the first-step equations for the mean time until two independent walks, one from
`x` and one from `y`, are at the same place. -/
structure IsMeet (C : Rev V) (M : V → V → ℝ) : Prop where
  diag : ∀ x, M x x = 0
  symm : ∀ x y, M x y = M y x
  nonneg : ∀ x y, 0 ≤ M x y
  step : ∀ x y, x ≠ y → C.L (fun a => M a y) x + C.L (fun b => M x b) y = 1

/-- The mean meeting time if one walk starts at `x` and the other one from the reversible law. -/
noncomputable def oneSided (C : Rev V) (M : V → V → ℝ) (x : V) : ℝ := C.E fun y => M x y

/-- The density of the law of the place where two walks from the reversible law meet. -/
noncomputable def meetDensity (C : Rev V) (M : V → V → ℝ) (x : V) : ℝ :=
  C.pi x * (1 + 2 * ∑ a, C.q x a * M a x)

variable {C : Rev V} {m M : V → V → ℝ}

omit [DecidableEq V] in
theorem L_E (C : Rev V) (f : V → V → ℝ) (x : V) :
    C.L (fun a => C.E fun y => f a y) x = C.E fun y => C.L (fun a => f a y) x := by
  simp only [L, E, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
theorem IsMeet.density_nonneg (hM : C.IsMeet M) (x : V) : 0 ≤ C.meetDensity M x :=
  mul_nonneg (C.pi_pos x).le (add_nonneg zero_le_one (mul_nonneg zero_le_two
    (sum_nonneg fun a _ => mul_nonneg (C.q_nonneg x a) (hM.nonneg a x))))

/-- The one-sided mean decreases at rate `1`, except for what is lost at the meeting place. -/
theorem IsMeet.L_oneSided (hM : C.IsMeet M) (x : V) :
    C.L (C.oneSided M) x = 1 - C.meetDensity M x := by
  set S := 1 + 2 * ∑ a, C.q x a * M a x with hS
  have h1 : ∀ y, C.L (fun a => M a y) x =
      (1 + (-1) * C.L (fun b => M x b) y) - S * (if y = x then 1 else 0) := by
    intro y
    by_cases h : y = x
    · subst h
      have e1 : C.L (fun a => M a y) y = -∑ a, C.q y a * M a y := by
        simp only [L, hM.diag, zero_sub, mul_neg, sum_neg_distrib]
      have e2 : C.L (fun b => M y b) y = -∑ a, C.q y a * M a y := by
        simp only [L, hM.diag, zero_sub, mul_neg, sum_neg_distrib]
        exact congrArg _ (sum_congr rfl fun a _ => by rw [hM.symm y a])
      rw [e1, e2, hS, ite_eq_left rfl]
      ring
    · have := hM.step x y (Ne.symm h)
      rw [ite_eq_right h]
      linarith
  have h2 : C.L (C.oneSided M) x = C.E fun y => C.L (fun a => M a y) x := C.L_E M x
  have h3 : C.E (fun y => if y = x then (1 : ℝ) else 0) = C.pi x := by
    unfold E
    simp
  have h4 : C.E (fun y => C.L (fun b => M x b) y) = 0 := C.E_L _
  rw [h2]
  simp only [h1]
  rw [C.E_sub, C.E_add, C.E_const, C.E_smul, C.E_smul, h3, h4]
  unfold meetDensity
  rw [hS]
  ring

theorem IsMeet.E_density (hM : C.IsMeet M) : C.E (C.meetDensity M) = 1 := by
  have h1 := C.E_L (C.oneSided M)
  rw [show C.L (C.oneSided M) = fun x => 1 - C.meetDensity M x from funext hM.L_oneSided,
    C.E_sub, C.E_const] at h1
  change C.E (fun x => C.meetDensity M x) = 1
  linarith

/-- The mean time from `x` to `z` is at most the mean time from `x` to a random place, plus the mean
time from there to `z`. -/
theorem IsHit.le_kemeny_add_far (hm : C.IsHit m) (hC : C.Irreducible) (x z : V) :
    m x z ≤ C.kemeny m + C.far m z := by
  have h := C.E_mono fun w => hit_triangle hm hC x w z
  rw [C.E_const, C.E_add] at h
  rw [← hm.kemeny_eq x]
  exact h

/-- **One walk from the reversible law**: compared with two such walks, the mean meeting time grows
by at most Kemeny's constant. -/
theorem IsMeet.oneSided_le (hM : C.IsMeet M) (hm : C.IsHit m) (hC : C.Irreducible) (z : V) :
    C.oneSided M z ≤ C.E (C.oneSided M) + C.kemeny m := by
  have h1 := hm.form_eq z (C.oneSided M)
  rw [C.form_symm] at h1
  have h2 : C.E (fun x => m x z * C.L (C.oneSided M) x) =
      C.far m z - C.E fun x => m x z * C.meetDensity M x := by
    unfold far
    rw [← C.E_sub]
    congr 1
    funext x
    rw [hM.L_oneSided]
    ring
  have h3 : C.E (fun x => m x z * C.meetDensity M x) ≤
      C.E fun x => (C.kemeny m + C.far m z) * C.meetDensity M x :=
    C.E_mono fun x => mul_le_mul_of_nonneg_right (hm.le_kemeny_add_far hC x z) (hM.density_nonneg x)
  rw [C.E_smul, show C.E (fun x => C.meetDensity M x) = 1 from hM.E_density, mul_one] at h3
  linarith

/-- **Two walks from the reversible law** (Proposition 4.1 of the paper): the mean meeting time is
at most half of Kemeny's constant. -/
theorem IsMeet.mean_le (hM : C.IsMeet M) (hm : C.IsHit m) :
    C.E (C.oneSided M) ≤ C.kemeny m / 2 := by
  have h1 : ∀ y, 0 ≤ (C.E (fun x => M x y * C.L (fun a => M a y) x) - C.oneSided M y) +
      1 / 4 * C.far m y := by
    intro y
    have h := C.form_nonneg fun x => M x y + (-(1 / 2)) * m x y
    have e : C.E (fun x => (M x y + (-(1 / 2)) * m x y) *
        C.L (fun a => M a y + (-(1 / 2)) * m a y) x) =
        C.E (fun x => M x y * C.L (fun a => M a y) x) +
          (-(1 / 2)) * C.E (fun x => M x y * C.L (fun a => m a y) x) +
        ((-(1 / 2)) * C.E (fun x => m x y * C.L (fun a => M a y) x) +
          1 / 4 * C.E (fun x => m x y * C.L (fun a => m a y) x)) := by
      rw [← C.E_smul, ← C.E_smul, ← C.E_smul, ← C.E_add, ← C.E_add, ← C.E_add]
      congr 1
      funext x
      rw [C.L_add, C.L_smul]
      ring
    have h2 : C.E (fun x => M x y) = C.oneSided M y := by
      unfold oneSided
      congr 1
      funext x
      exact hM.symm x y
    rw [e, C.form_symm (fun x => m x y) (fun x => M x y), hm.form_eq y, hm.form_eq y, hm.diag,
      hM.diag, h2] at h
    unfold far
    linarith
  have h2 := C.E_nonneg h1
  rw [C.E_add, C.E_sub, C.E_smul, show C.E (fun y => C.far m y) = C.kemeny m from hm.E_far,
    show C.E (fun y => C.oneSided M y) = C.E (C.oneSided M) from rfl] at h2
  have h3 : C.E (fun y => C.E fun x => M x y * C.L (fun a => M a y) x) =
      C.E fun y => C.E fun x => M x y * C.L (fun b => M x b) y := by
    unfold E
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hM.symm x y, show (fun a => M a y) = fun b => M y b from funext fun a => hM.symm a y]
    ring
  have h4 : C.E (fun y => C.E fun x => M x y * C.L (fun a => M a y) x) +
      C.E (fun y => C.E fun x => M x y * C.L (fun b => M x b) y) = C.E (C.oneSided M) := by
    rw [← C.E_add]
    refine congrArg C.E (funext fun y => ?_)
    rw [← C.E_add]
    unfold oneSided
    refine congrArg C.E (funext fun x => ?_)
    by_cases h : x = y
    · subst h
      rw [hM.diag]
      ring
    · rw [← mul_add, hM.step x y h, mul_one, hM.symm]
  linarith

end Rev

/-! ### Finite mean hitting times need an irreducible chain -/

omit [DecidableEq V] in
/-- If the first-step equations have a solution, the walk can go from every place to every other. -/
theorem Rev.IsHit.irreducible {C : Rev V} {m : V → V → ℝ} (hm : C.IsHit m) : C.Irreducible := by
  classical
  intro x y
  by_contra hxy
  let s : V → ℝ := fun a => if Relation.ReflTransGen (fun a b => 0 < C.q a b) x a then 1 else 0
  have hs : ∀ a, s a = if Relation.ReflTransGen (fun a b => 0 < C.q a b) x a then 1 else 0 :=
    fun _ => rfl
  have h1 : ∀ a, C.L s a = 0 := by
    intro a
    refine sum_eq_zero fun b _ => ?_
    by_cases hab : C.q a b = 0
    · rw [hab, zero_mul]
    · have h2 : 0 < C.q a b := lt_of_le_of_ne (C.q_nonneg a b) (Ne.symm hab)
      have h3 : 0 < C.q b a := by
        have h4 := C.rev a b
        have h5 := mul_pos (C.pi_pos a) h2
        rw [h4] at h5
        exact (pos_iff_pos_of_mul_pos h5).1 (C.pi_pos b)
      have h4 : Relation.ReflTransGen (fun a b => 0 < C.q a b) x a ↔
          Relation.ReflTransGen (fun a b => 0 < C.q a b) x b := ⟨fun h => h.tail h2, fun h => h.tail h3⟩
      rw [hs, hs]
      simp only [h4, sub_self, mul_zero]
  have h2 := C.form_symm s fun v => m v y
  rw [show (fun x => m x y * C.L s x) = fun _ => 0 from funext fun v => by rw [h1, mul_zero],
    C.E_const] at h2
  have h3 : (fun v => s v * C.L (fun a => m a y) v) = s := by
    funext v
    by_cases hv : Relation.ReflTransGen (fun a b => 0 < C.q a b) x v
    · rw [hm.step v y fun h => hxy (h ▸ hv), mul_one]
    · rw [hs, ite_eq_right hv, zero_mul]
  rw [h3] at h2
  have h4 : 0 < C.E s := by
    refine sum_pos' (fun v _ => mul_nonneg (C.pi_pos v).le ?_) ⟨x, mem_univ x, ?_⟩
    · rw [hs]
      split_ifs <;> norm_num
    · rw [hs, ite_eq_left Relation.ReflTransGen.refl, mul_one]
      exact C.pi_pos x
  linarith

/-! ### The random processes -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The first-step equation for mean times of entry. -/
theorem meanHit_balance {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Finite S]
    {rate : S → Measure S} {A : Set S} (hr : ∀ s, rate s Set.univ ≠ ∞) {s : S} (hs : s ∉ A)
    (hne : rate s Set.univ ≠ 0) :
    rate s Set.univ * meanHit rate A s = 1 + ∫⁻ y, meanHit rate A y ∂rate s := by
  have h4 := mean_spent_step hr hs
  simp only [← meanHit_eq_spent hr] at h4
  rw [lintegral_jump hne, ← mul_one_add] at h4
  rw [h4, ← mul_assoc, ENNReal.mul_inv_cancel hne (hr s), one_mul]

variable (C : Rev V)

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem mv_left {x y : V} (h : x ≠ y) (a : V) : Rev.mv x a {x, y} = {a, y} := by
  unfold Rev.mv
  rw [image_insert, image_singleton, update_self, update_of_ne h.symm, id]

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem mv_right {x y : V} (h : x ≠ y) (b : V) : Rev.mv y b {x, y} = {x, b} := by
  unfold Rev.mv
  rw [image_insert, image_singleton, update_self, update_of_ne h, id]

theorem mergeTime_of_card {A : Finset V} (hA : A.card ≤ 1) : mergeTime C A = 0 := by
  unfold mergeTime
  rw [meanHit_eq_spent (merge_ne_top C), mean_spent_of_mem (merge_ne_top C)]
  exact hA

variable {C}

/-- The mean meeting times solve the first-step equations. -/
theorem isMeet (hC : C.Irreducible) : C.IsMeet fun x y => (mergeTime C {x, y}).toReal := by
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ENNReal.toReal_nonneg, fun x y hxy => ?_⟩
  · rw [mergeTime_of_card C (by simp), ENNReal.toReal_zero]
  · rw [pair_comm]
  · obtain ⟨m, hm⟩ := exists_isHit hC
    have hpos : 0 < C.out x := by
      have h1 := hm.step x y hxy
      rcases (Rev.out_nonneg (C := C) x).eq_or_lt with h | h
      · exfalso
        unfold Rev.out at h
        have h2 := (sum_eq_zero_iff_of_nonneg fun a _ => C.q_nonneg x a).1 h.symm
        unfold Rev.L at h1
        rw [sum_eq_zero fun a ha => by rw [h2 a ha, zero_mul]] at h1
        exact zero_ne_one h1
      · exact h
    have hy : 0 ≤ C.out y := Rev.out_nonneg y
    have h0 : ({x, y} : Finset V) ∉ {B : Finset V | B.card ≤ 1} := by
      rw [Set.mem_ofPred_eq, card_pair hxy]
      norm_num
    have hsum : ∑ v ∈ ({x, y} : Finset V), C.out v = C.out x + C.out y := sum_pair hxy
    have hne : mergeRate C {x, y} Set.univ ≠ 0 := by
      rw [mergeRate_univ, hsum]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have h1 := meanHit_balance (merge_ne_top C) h0 hne
    rw [lintegral_mergeRate, mergeRate_univ, hsum, sum_pair hxy] at h1
    simp only [mv_left hxy, mv_right hxy] at h1
    change ENNReal.ofReal (C.out x + C.out y) * mergeTime C {x, y} =
      1 + (∑ a, ENNReal.ofReal (C.q x a) * mergeTime C {a, y} +
        ∑ b, ENNReal.ofReal (C.q y b) * mergeTime C {x, b}) at h1
    have hf1 : ∀ a ∈ (univ : Finset V), ENNReal.ofReal (C.q x a) * mergeTime C {a, y} ≠ ∞ :=
      fun a _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin a y)
    have hf2 : ∀ b ∈ (univ : Finset V), ENNReal.ofReal (C.q y b) * mergeTime C {x, b} ≠ ∞ :=
      fun b _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x b)
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 hf1, ENNReal.sum_ne_top.2 hf2⟩), ENNReal.toReal_one,
      ENNReal.toReal_add (ENNReal.sum_ne_top.2 hf1) (ENNReal.sum_ne_top.2 hf2),
      ENNReal.toReal_sum hf1, ENNReal.toReal_sum hf2] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (C.q_nonneg _ _)] at h2
    unfold Rev.L
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    change C.out x * _ - _ + (C.out y * _ - _) = 1
    linarith

/-! ### Three walks -/

section Maps

variable {W ι : Type*} [Fintype ι] (c : ℝ≥0∞) (w : ι → ℝ≥0∞) (g : ι → W → W)

theorem ahead_add (n : ℕ) (φ ψ : (W → W) → ℝ≥0∞) (M : W → W) :
    (ahead c w g)^[n] (fun M => φ M + ψ M) M = (ahead c w g)^[n] φ M + (ahead c w g)^[n] ψ M := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
    unfold ahead at ih ⊢
    simp only [ih, mul_add, sum_add_distrib]
    ring

end Maps

/-- **Triangle inequality for mean meeting times.**  Three walks that merge when they meet: once the
first and the third have met, and the second and the third have met, all are one. -/
theorem mergeTime_triangle (C : Rev V) (x y z : V) :
    mergeTime C {x, y} ≤ mergeTime C {x, z} + mergeTime C {z, y} := by
  obtain ⟨δ, h0, h1, h⟩ := exists_step C
  have ht := (times_eq C h0 h1 h).1
  rw [ht, ht, ht, ← mul_add, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) δ
  rw [← ahead_add]
  refine ahead_mono _ _ _ n (fun M => ?_) id
  have hc : ∀ a b : V, (({a, b} : Finset V).image M).card ≤ 1 ↔ M a = M b := by
    intro a b
    rw [image_insert, image_singleton]
    by_cases hab : M a = M b
    · simp [hab]
    · rw [card_pair hab]
      simp [hab]
  have h2 : ∀ a b : V, M a = M b → ({B : Finset V | B.card ≤ 1}ᶜ.indicator (fun _ => (1 : ℝ≥0∞))
      (({a, b} : Finset V).image M)) = 0 := fun a b hab =>
    Set.indicator_of_notMem (s := {B : Finset V | B.card ≤ 1}ᶜ) (fun h' => h' ((hc a b).2 hab)) _
  have h3 : ∀ a b : V, M a ≠ M b → ({B : Finset V | B.card ≤ 1}ᶜ.indicator (fun _ => (1 : ℝ≥0∞))
      (({a, b} : Finset V).image M)) = 1 := fun a b hab =>
    Set.indicator_of_mem (s := {B : Finset V | B.card ≤ 1}ᶜ) (fun h' => hab ((hc a b).1 h')) _
  by_cases hxz : M x = M z
  · by_cases hzy : M z = M y
    · rw [h2 x y (hxz.trans hzy)]
      exact zero_le
    · rw [h3 z y hzy, h3 x y (by rwa [hxz])]
      exact le_add_self
  · rw [h3 x z hxz]
    refine le_trans ?_ le_self_add
    exact Set.indicator_le_self' (fun _ _ => zero_le) _

/-! ### The theorems -/

/-- Kemeny's constant in terms of the solution of the first-step equations. -/
theorem kemenyTime_eq_ofReal {m : V → V → ℝ} (hm : C.IsHit m) (hC : C.Irreducible) :
    kemenyTime C = ENNReal.ofReal (C.kemeny m) := by
  have h0 : ∀ x z, 0 ≤ m x z := hm.nonneg hC
  unfold kemenyTime hitTime Rev.kemeny
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun z _ =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)]
  refine sum_congr rfl fun z _ => ?_
  rw [meanHit_walk hC hm, ENNReal.ofReal_mul (mul_pos (C.pi_pos x) (C.pi_pos z)).le]

/-- A finite Kemeny constant means that the chain is irreducible. -/
theorem irreducible_of_kemeny (h : kemenyTime C ≠ ∞) : C.Irreducible := by
  refine (isHit fun x z hxz => h ?_).irreducible
  unfold kemenyTime hitTime
  refine ENNReal.sum_eq_top.2 ⟨x, mem_univ x, ENNReal.sum_eq_top.2 ⟨z, mem_univ z, ?_⟩⟩
  rw [show meanHit (walkRate C) {z} x = ∞ from
    top_le_iff.1 (hxz ▸ mean_spent_le (walk_ne_top C)), ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (mul_pos (C.pi_pos x) (C.pi_pos z))).ne'

omit [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem ofReal_E {f : V → V → ℝ≥0∞} (hf : ∀ x y, f x y ≠ ∞) (x : V) :
    ∑ y, ENNReal.ofReal (C.pi y) * f x y = ENNReal.ofReal (C.E fun y => (f x y).toReal) := by
  unfold Rev.E
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (C.pi_pos y).le ENNReal.toReal_nonneg]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (C.pi_pos y).le, ENNReal.ofReal_toReal (hf x y)]

/-- **Two walks from the reversible law.**  For every finite reversible chain, the mean time until
two independent walks meet, both started from the reversible law, is at most half of Kemeny's
constant. -/
theorem mean_mergeTime_le (C : Rev V) :
    ∑ x, ENNReal.ofReal (C.pi x) * ∑ y, ENNReal.ofReal (C.pi y) * mergeTime C {x, y} ≤
      kemenyTime C / 2 := by
  by_cases h : kemenyTime C = ∞
  · rw [h, ENNReal.top_div_of_ne_top (by norm_num)]
    exact le_top
  have hC := irreducible_of_kemeny h
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  have h1 := (isMeet hC).mean_le hm
  have h2 : ∑ x, ENNReal.ofReal (C.pi x) * ∑ y, ENNReal.ofReal (C.pi y) * mergeTime C {x, y} =
      ENNReal.ofReal (C.E (C.oneSided fun x y => (mergeTime C {x, y}).toReal)) := by
    have h3 : ∀ x, 0 ≤ C.oneSided (fun x y => (mergeTime C {x, y}).toReal) x := fun x =>
      C.E_nonneg fun y => ENNReal.toReal_nonneg
    unfold Rev.E
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (C.pi_pos x).le (h3 x)]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (C.pi_pos x).le, ofReal_E hfin]
    rfl
  rw [h2, kemenyTime_eq_ofReal hm hC, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal h1

/-- **One walk from the reversible law.**  For every finite reversible chain, the mean time until
two independent walks meet, one started at `x` and the other from the reversible law, is at most
`3 / 2` of Kemeny's constant. -/
theorem oneSided_mergeTime_le (C : Rev V) (x : V) :
    ∑ y, ENNReal.ofReal (C.pi y) * mergeTime C {x, y} ≤ 3 / 2 * kemenyTime C := by
  by_cases h : kemenyTime C = ∞
  · rw [h, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hC := irreducible_of_kemeny h
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  have h1 := (isMeet hC).mean_le hm
  have h2 := (isMeet hC).oneSided_le hm hC x
  rw [ofReal_E hfin, kemenyTime_eq_ofReal hm hC, show (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  change C.oneSided (fun x y => (mergeTime C {x, y}).toReal) x ≤ _
  linarith

/-- **Two walks from any two places.**  For every finite reversible chain, the mean time until two
independent walks meet is at most three times Kemeny's constant. -/
theorem mergeTime_pair_le (C : Rev V) (x y : V) : mergeTime C {x, y} ≤ 3 * kemenyTime C := by
  have h1 : ∑ z, ENNReal.ofReal (C.pi z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => (C.pi_pos z).le, C.pi_sum, ENNReal.ofReal_one]
  calc mergeTime C {x, y} = ∑ z, ENNReal.ofReal (C.pi z) * mergeTime C {x, y} := by
        rw [← sum_mul, h1, one_mul]
    _ ≤ ∑ z, ENNReal.ofReal (C.pi z) * (mergeTime C {x, z} + mergeTime C {y, z}) := by
        refine sum_le_sum fun z _ => mul_le_mul_right ?_ _
        rw [pair_comm y z]
        exact mergeTime_triangle C x y z
    _ = ∑ z, ENNReal.ofReal (C.pi z) * mergeTime C {x, z} +
          ∑ z, ENNReal.ofReal (C.pi z) * mergeTime C {y, z} := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ 3 / 2 * kemenyTime C + 3 / 2 * kemenyTime C :=
        add_le_add (oneSided_mergeTime_le C x) (oneSided_mergeTime_le C y)
    _ = 3 * kemenyTime C := by
        rw [← add_mul, ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 3 = 3 * 2 by norm_num,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end Coal
