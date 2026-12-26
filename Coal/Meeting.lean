module

public import Coal.Spectral

/-!
**The meeting time of independent walks**: the three bounds in Section 4 of the paper, said about
independent walks that keep walking after they have met.  In the other files two walks merge when
they meet.  Until that moment there is no difference, and here this is proved.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Rev

variable {C : Rev V} {m : V → V → ℝ}

/-- A function without energy is constant. -/
theorem IsHit.eq_of_form_eq_zero (hm : C.IsHit m) {f : V → ℝ}
    (hf : C.E (fun x => f x * C.L f x) = 0) (x y : V) : f x = f y := by
  have h : ∀ z, f z = C.E f := by
    intro z
    have h1 := C.form_sq_le f fun x => m x z
    rw [hf, zero_mul, hm.form_eq z f] at h1
    have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  rw [h x, h y]

/-- The first-step equations for two walks have only one solution. -/
theorem IsHit.unique_pair (hm : C.IsHit m) {w : V → V → ℝ} (h0 : ∀ x, w x x = 0)
    (h : ∀ x y, x ≠ y → C.L (fun a => w a y) x + C.L (fun b => w x b) y = 0) (x y : V) :
    w x y = 0 := by
  have h1 : ∀ x y, w x y * (C.L (fun a => w a y) x + C.L (fun b => w x b) y) = 0 := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, h0, zero_mul]
    · rw [h x y hxy, mul_zero]
  have h2 : C.E (fun y => C.E fun x => w x y * C.L (fun a => w a y) x) +
      C.E (fun x => C.E fun y => w x y * C.L (fun b => w x b) y) = 0 := by
    have e : C.E (fun x => C.E fun y => w x y * C.L (fun b => w x b) y) =
        C.E (fun y => C.E fun x => w x y * C.L (fun b => w x b) y) := by
      simp only [E, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    rw [e, ← C.E_add]
    have e2 : ∀ y, C.E (fun x => w x y * C.L (fun a => w a y) x) +
        C.E (fun x => w x y * C.L (fun b => w x b) y) = 0 := by
      intro y
      rw [← C.E_add]
      have : (fun x => w x y * C.L (fun a => w a y) x + w x y * C.L (fun b => w x b) y) =
          fun _ => 0 := by
        funext x
        rw [← mul_add]
        exact h1 x y
      rw [this, C.E_const]
    simp only [e2]
    exact C.E_const 0
  have h3 : ∀ y, 0 ≤ C.E (fun x => w x y * C.L (fun a => w a y) x) := fun y =>
    C.form_nonneg fun a => w a y
  have h4 : 0 ≤ C.E (fun x => C.E fun y => w x y * C.L (fun b => w x b) y) :=
    C.E_nonneg fun x => C.form_nonneg fun b => w x b
  have h5 : C.E (fun y => C.E fun x => w x y * C.L (fun a => w a y) x) = 0 :=
    le_antisymm (by linarith) (C.E_nonneg h3)
  have h6 := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (C.pi_pos y).le (h3 y)).1 h5 y
    (mem_univ y)
  have h7 := (mul_eq_zero.1 h6).resolve_left (C.pi_pos y).ne'
  rw [hm.eq_of_form_eq_zero h7 x y, h0]

end Rev

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {C : Rev V}

omit [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem met_pair {x y : V} : ![x, y] ∈ Met (Fin 2) V ↔ x = y := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    exact ⟨0, 1, by decide, h⟩

/-- **Two merging walkers and two independent walks.**  The mean time until two walkers that merge
when they meet have become one is the mean time until two independent walks are at the same
place. -/
theorem mergeTime_pair (hC : C.Irreducible) (x y : V) :
    mergeTime C {x, y} = meetTime C ![x, y] := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hM := isMeet hC
  have hu := isFirst (ι := Fin 2) hC (by simp)
  have h1 := hm.unique_pair
    (w := fun x y => (mergeTime C {x, y}).toReal - (meetTime C ![x, y]).toReal)
    (fun x => by rw [hM.diag, hu.met _ (met_pair.2 rfl), sub_zero]) (fun x y hxy => ?_) x y
  · have h2 : meetTime C ![x, y] ≠ ∞ := ne_top_of_le_ne_top (mergeTime_lt_top hC {x, y}).ne
      (meetTime_le_pair hC (i := (0 : Fin 2)) (j := 1) (by decide) ![x, y])
    exact (ENNReal.toReal_eq_toReal_iff' (mergeTime_lt_top hC _).ne h2).1 (sub_eq_zero.1 h1)
  · have h3 := hM.step x y hxy
    have h4 := hu.step ![x, y] fun h => hxy (met_pair.1 h)
    rw [Fin.sum_univ_two] at h4
    unfold Rev.PL at h4
    have e0 : ∀ a, update ![x, y] 0 a = ![a, y] := by
      intro a
      ext i
      fin_cases i <;> simp
    have e1 : ∀ b, update ![x, y] 1 b = ![x, b] := by
      intro b
      ext i
      fin_cases i <;> simp
    simp only [e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    have h5 : ∀ (f g : V → ℝ) (z : V), C.L (fun a => f a - g a) z = C.L f z - C.L g z := by
      intro f g z
      unfold Rev.L
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [h5, h5]
    linarith

/-- The mean hitting times in the form in which the bounds need them. -/
theorem toReal_hitTime (hC : C.Irreducible) {m : V → V → ℝ} (hm : C.IsHit m) (x z : V) :
    (hitTime C x z).toReal = m x z := by
  unfold hitTime
  rw [meanHit_walk hC hm, ENNReal.toReal_ofReal (hm.nonneg hC x z)]

/-- **Proposition 4.3 of the paper.**  One walk starts at `a`, another one from the reversible law,
and they are independent.  The mean time until they are at the same place is at most half of
Kemeny's constant plus a quarter of the mean absolute difference of two mean hitting times of `a`,
and this is less than Kemeny's constant. -/
theorem oneSided_meetTime_le [Nontrivial V] (hC : C.Irreducible) (a : V) :
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ kemenyTime C / 2 +
        ENNReal.ofReal (1 / 4 * ∑ y, C.pi y * ∑ x, C.pi x *
          |(hitTime C x a).toReal - (hitTime C y a).toReal|) ∧
      kemenyTime C / 2 + ENNReal.ofReal (1 / 4 * ∑ y, C.pi y * ∑ x, C.pi x *
          |(hitTime C x a).toReal - (hitTime C y a).toReal|) < kemenyTime C := by
  constructor
  · simp only [← mergeTime_pair hC]
    exact oneSided_mergeTime_le_half_add C hC a
  · obtain ⟨m, hm⟩ := exists_isHit hC
    have h1 := hm.E_abs_lt hC a
    have h2 := hm.kemeny_pos hC
    simp only [toReal_hitTime hC hm]
    have h3 : 0 ≤ 1 / 4 * ∑ y, C.pi y * ∑ x, C.pi x * |m x a - m y a| :=
      mul_nonneg (by norm_num) (sum_nonneg fun y _ => mul_nonneg (C.pi_pos y).le
        (sum_nonneg fun x _ => mul_nonneg (C.pi_pos x).le (abs_nonneg _)))
    rw [kemenyTime_eq_ofReal hm hC, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_add (by linarith) h3,
      ENNReal.ofReal_lt_ofReal_iff h2]
    change ∑ y, C.pi y * ∑ x, C.pi x * |m x a - m y a| < _ at h1
    linarith

/-- **Proposition 4.3, the general part.**  The first walk starts from a law `μ`.  With
`G x z = E_π H_z - E_x H_z` and `∑ x, μ x * G x z ≥ -t` for all `z`, the mean time until the two
walks are at the same place is at most half of the sum of Kemeny's constant and `t`. -/
theorem sum_oneSided_meetTime_le (hC : C.Irreducible) {μ : V → ℝ} (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) {t : ℝ} (ht : ∀ z, -t ≤ ∑ x, μ x *
      (∑ y, C.pi y * (hitTime C y z).toReal - (hitTime C x z).toReal)) :
    ∑ x, ENNReal.ofReal (μ x) * ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![x, y] ≤
      (kemenyTime C + ENNReal.ofReal t) / 2 := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  simp only [toReal_hitTime hC hm] at ht
  set γ : V → ℝ := fun z => ∑ x, μ x * C.green m x z with hγ
  have hLγ : ∀ z, C.L γ z = μ z / C.pi z - 1 := by
    intro z
    have e : C.L γ z = ∑ x, μ x * C.L (fun a => C.green m a x) z := by
      unfold Rev.L
      simp only [hγ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hm.green_symm x z, hm.green_symm x a]
      ring
    rw [e]
    simp only [hm.L_green, mul_sub, mul_one, sum_sub_distrib, h1]
    rw [sum_eq_single z]
    · rw [ite_eq_left rfl]
      ring
    · intro x _ hx
      rw [ite_eq_right (Ne.symm hx), zero_div, mul_zero]
    · exact fun h => absurd (mem_univ z) h
  have hEγ : C.E γ = 0 := by
    have e : C.E γ = ∑ x, μ x * C.E fun z => C.green m z x := by
      unfold Rev.E
      simp only [hγ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
      rw [hm.green_symm x z]
      ring
    rw [e]
    simp only [Rev.E_green, mul_zero, sum_const_zero]
  have ht' : ∀ z, -t ≤ γ z := ht
  have ht0 : 0 ≤ t := by
    have h2 := C.E_mono ht'
    rw [C.E_const, hEγ] at h2
    linarith
  have h3 := (isMeet hC).sum_oneSided_le' hm h0 h1 hLγ hEγ ht'
  have h4 : ∑ x, ENNReal.ofReal (μ x) * ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![x, y] =
      ENNReal.ofReal (∑ x, μ x * C.oneSided (fun x y => (mergeTime C {x, y}).toReal) x) := by
    have h6 : ∀ x, 0 ≤ C.oneSided (fun x y => (mergeTime C {x, y}).toReal) x := fun x =>
      C.E_nonneg fun y => ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (h0 x) (h6 x)]
    refine sum_congr rfl fun x _ => ?_
    simp only [← mergeTime_pair hC]
    rw [ofReal_E hfin, ENNReal.ofReal_mul (h0 x)]
    rfl
  have h5 : 0 ≤ C.kemeny m := sum_nonneg fun x _ => sum_nonneg fun z _ =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (hm.nonneg hC x z)
  rw [h4, kemenyTime_eq_ofReal hm hC, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_add h5 ht0, ← ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal h3

/-- **Proposition 4.4 of the paper.**  Two independent walks, one started at `x` and the other at
`y`, are at the same place for the first time after a mean time of at most `3 / 2` of Kemeny's
constant. -/
theorem meetTime_pair_le (C : Rev V) (x y : V) : meetTime C ![x, y] ≤ 3 / 2 * kemenyTime C := by
  by_cases h : kemenyTime C = ∞
  · rw [h, ENNReal.mul_top (by norm_num)]
    exact le_top
  rw [← mergeTime_pair (irreducible_of_kemeny h)]
  exact mergeTime_pair_le_half C x y

end Coal
