import Mathlib

/-!
Finite reversible chains in continuous time: the generator, the Dirichlet form, and what the mean
hitting times say about a function (point evaluation).
-/

open Finset

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite reversible chain in continuous time: `q x y` is the rate at which the walk jumps from
`x` to `y`, and `pi` is its reversible law. -/
structure Rev (V : Type*) [Fintype V] where
  pi : V → ℝ
  q : V → V → ℝ
  pi_pos : ∀ x, 0 < pi x
  pi_sum : ∑ x, pi x = 1
  q_nonneg : ∀ x y, 0 ≤ q x y
  rev : ∀ x y, pi x * q x y = pi y * q y x

namespace Rev

variable (C : Rev V)

/-- The mean of `f` under the reversible law. -/
noncomputable def E (f : V → ℝ) : ℝ := ∑ x, C.pi x * f x

/-- Minus the generator. -/
noncomputable def L (f : V → ℝ) (x : V) : ℝ := ∑ y, C.q x y * (f x - f y)

theorem E_add (f g : V → ℝ) : C.E (fun x => f x + g x) = C.E f + C.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (f g : V → ℝ) : C.E (fun x => f x - g x) = C.E f - C.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_smul (c : ℝ) (f : V → ℝ) : C.E (fun x => c * f x) = c * C.E f := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem E_const (c : ℝ) : C.E (fun _ => c) = c := by
  simp only [E, ← sum_mul, C.pi_sum, one_mul]

theorem E_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : C.E f ≤ C.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.pi_pos x).le

theorem E_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ C.E f :=
  sum_nonneg fun x _ => mul_nonneg (C.pi_pos x).le (h x)

/-- The Dirichlet form as a sum over ordered pairs. -/
theorem two_mul_form (f g : V → ℝ) : 2 * C.E (fun x => f x * C.L g x) =
    ∑ x, ∑ y, C.pi x * C.q x y * ((f x - f y) * (g x - g y)) := by
  have h1 : C.E (fun x => f x * C.L g x) =
      ∑ x, ∑ y, C.pi x * C.q x y * (f x * (g x - g y)) := by
    simp only [E, L, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h2 : C.E (fun x => f x * C.L g x) =
      ∑ x, ∑ y, C.pi x * C.q x y * (-(f y * (g x - g y))) := by
    rw [h1, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [C.rev y x]
    ring
  rw [two_mul]
  nth_rewrite 1 [h1]
  rw [h2, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem form_symm (f g : V → ℝ) : C.E (fun x => f x * C.L g x) = C.E (fun x => g x * C.L f x) := by
  have h1 := C.two_mul_form f g
  have h2 := C.two_mul_form g f
  have h3 : ∑ x, ∑ y, C.pi x * C.q x y * ((f x - f y) * (g x - g y)) =
      ∑ x, ∑ y, C.pi x * C.q x y * ((g x - g y) * (f x - f y)) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  linarith

theorem form_nonneg (f : V → ℝ) : 0 ≤ C.E (fun x => f x * C.L f x) := by
  have h1 := C.two_mul_form f f
  have h2 : 0 ≤ ∑ x, ∑ y, C.pi x * C.q x y * ((f x - f y) * (f x - f y)) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (C.pi_pos x).le (C.q_nonneg x y)) (mul_self_nonneg _)
  linarith

theorem E_L (f : V → ℝ) : C.E (C.L f) = 0 := by
  have h := C.form_symm (fun _ => 1) f
  have h1 : C.L (fun _ => 1) = fun _ => 0 := by
    funext x
    simp [L]
  rw [h1] at h
  simp only [one_mul, mul_zero] at h
  rw [show C.E (C.L f) = C.E (fun x => C.L f x) from rfl, h, C.E_const]

theorem L_add (f g : V → ℝ) (x : V) : C.L (fun y => f y + g y) x = C.L f x + C.L g x := by
  simp only [L, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem L_smul (c : ℝ) (f : V → ℝ) (x : V) : C.L (fun y => c * f y) x = c * C.L f x := by
  simp only [L, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Cauchy-Schwarz for the Dirichlet form. -/
theorem form_sq_le (f g : V → ℝ) : C.E (fun x => f x * C.L g x) ^ 2 ≤
    C.E (fun x => f x * C.L f x) * C.E (fun x => g x * C.L g x) := by
  have key : ∀ t : ℝ, 0 ≤ C.E (fun x => g x * C.L g x) * (t * t) +
      2 * C.E (fun x => f x * C.L g x) * t + C.E (fun x => f x * C.L f x) := by
    intro t
    have h := C.form_nonneg fun x => f x + t * g x
    have e : C.E (fun x => (f x + t * g x) * C.L (fun y => f y + t * g y) x) =
        C.E (fun x => f x * C.L f x) + t * C.E (fun x => f x * C.L g x) +
          (t * C.E (fun x => g x * C.L f x) + t * t * C.E (fun x => g x * C.L g x)) := by
      rw [← C.E_smul, ← C.E_smul, ← C.E_smul, ← C.E_add, ← C.E_add, ← C.E_add]
      congr 1
      funext x
      rw [C.L_add, C.L_smul]
      ring
    rw [e, C.form_symm g f] at h
    linarith
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

/-! ### Mean hitting times -/

/-- `m x z` solves the first-step equations for the mean time to go from `x` to `z`: it is `0` at
`x = z`, and elsewhere the mean time decreases at unit rate along the walk. -/
structure IsHit (m : V → V → ℝ) : Prop where
  diag : ∀ z, m z z = 0
  step : ∀ x z, x ≠ z → C.L (fun y => m y z) x = 1

/-- Kemeny's constant: the mean time to go from a random point to an independent random point. -/
noncomputable def kemeny (m : V → V → ℝ) : ℝ := ∑ x, ∑ z, C.pi x * C.pi z * m x z

variable {C} {m : V → V → ℝ}

theorem IsHit.L_eq (hm : C.IsHit m) (z x : V) :
    C.L (fun y => m y z) x = 1 - (if x = z then 1 else 0) / C.pi z := by
  by_cases h : x = z
  · subst h
    have h0 := C.E_L fun y => m y x
    unfold E at h0
    rw [← add_sum_erase _ _ (mem_univ x)] at h0
    have h1 : ∑ y ∈ univ.erase x, C.pi y * C.L (fun y => m y x) y = ∑ y ∈ univ.erase x, C.pi y :=
      sum_congr rfl fun y hy => by rw [hm.step y x (ne_of_mem_erase hy), mul_one]
    have h2 := add_sum_erase univ C.pi (mem_univ x)
    rw [C.pi_sum] at h2
    have h3 := C.pi_pos x
    simp only [ite_true]
    rw [h1] at h0
    field_simp
    linarith
  · simp [h, hm.step x z h]

/-- `a z`, the mean time to reach `z` from a random point. -/
noncomputable def far (C : Rev V) (m : V → V → ℝ) (z : V) : ℝ := C.E fun x => m x z

theorem IsHit.form_eq (hm : C.IsHit m) (z : V) (f : V → ℝ) :
    C.E (fun x => f x * C.L (fun y => m y z) x) = C.E f - f z := by
  have h1 : (fun x => f x * C.L (fun y => m y z) x) =
      fun x => f x - f x * ((if x = z then 1 else 0) / C.pi z) := by
    funext x
    rw [hm.L_eq]
    ring
  rw [h1, C.E_sub]
  congr 1
  unfold E
  rw [sum_eq_single z]
  · have := C.pi_pos z
    simp only [ite_true]
    field_simp
  · intro x _ hx
    simp [hx]
  · simp

theorem IsHit.far_nonneg (hm : C.IsHit m) (z : V) : 0 ≤ C.far m z := by
  have h := C.form_nonneg fun y => m y z
  rw [hm.form_eq z, hm.diag, sub_zero] at h
  exact h

/-- **Point evaluation.** -/
theorem IsHit.eval (hm : C.IsHit m) (z : V) (f : V → ℝ) :
    (f z - C.E f) ^ 2 ≤ C.far m z * C.E (fun x => f x * C.L f x) := by
  have h := C.form_sq_le f fun y => m y z
  rw [hm.form_eq z, hm.form_eq z, hm.diag, sub_zero] at h
  calc (f z - C.E f) ^ 2 = (C.E f - f z) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by rw [mul_comm]; rfl

theorem IsHit.E_far (_hm : C.IsHit m) : C.E (C.far m) = C.kemeny m := by
  unfold E far kemeny E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- Kemeny's constant does not depend on the starting point. -/
theorem IsHit.kemeny_eq (hm : C.IsHit m) (x : V) : ∑ z, C.pi z * m x z = C.kemeny m := by
  have h1 : C.L (fun x => ∑ z, C.pi z * m x z) = fun _ => 0 := by
    funext y
    have h2 : C.L (fun x => ∑ z, C.pi z * m x z) y = ∑ z, C.pi z * C.L (fun x => m x z) y := by
      simp only [L, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    have h3 : ∀ z, C.pi z * C.L (fun x => m x z) y = C.pi z - if y = z then 1 else 0 := by
      intro z
      have := C.pi_pos z
      rw [hm.L_eq]
      field_simp
    rw [h2]
    simp only [h3, sum_sub_distrib, C.pi_sum, sum_ite_eq, mem_univ, ite_true, sub_self]
  have h2 := hm.eval x fun x => ∑ z, C.pi z * m x z
  rw [h1] at h2
  simp only [mul_zero, C.E_const] at h2
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg _))
  have h4 : C.E (fun x => ∑ z, C.pi z * m x z) = C.kemeny m := by
    unfold E kemeny
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  linarith

/-- The variance is at most Kemeny's constant times the Dirichlet form. -/
theorem IsHit.var_le (hm : C.IsHit m) (f : V → ℝ) :
    C.E (fun x => f x ^ 2) - C.E f ^ 2 ≤ C.kemeny m * C.E (fun x => f x * C.L f x) := by
  have h1 : C.E (fun z => (f z - C.E f) ^ 2) = C.E (fun x => f x ^ 2) - C.E f ^ 2 := by
    have : (fun z => (f z - C.E f) ^ 2) =
        fun z => f z ^ 2 + (-(2 * C.E f)) * f z + C.E f ^ 2 := by
      funext z
      ring
    rw [this, C.E_add, C.E_add, C.E_smul, C.E_const]
    ring
  rw [← h1, ← hm.E_far, mul_comm, ← C.E_smul]
  refine C.E_mono fun z => ?_
  rw [mul_comm]
  exact hm.eval z f

/-! ### What the rest of the proof uses -/

/-- The four facts about `h = 1 + a` that are used below, for a chain with Kemeny constant `1`. -/
structure Good (C : Rev V) (h : V → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ h x
  mean : C.E h = 2
  vanish : ∀ f z, f z = 0 → C.E (fun x => f x ^ 2) ≤ h z * C.E (fun x => f x * C.L f x)
  eval : ∀ b, 0 < b → ∀ f z, f z ^ 2 ≤
    (h z - 1 + 2 / b) * (C.E (fun x => f x * C.L f x) + b * C.E (fun x => f x ^ 2 / h x))

theorem sq_E_mul_le (C : Rev V) {h : V → ℝ} (hh : ∀ x, 0 < h x) (f : V → ℝ) :
    C.E f ^ 2 ≤ C.E h * C.E (fun x => f x ^ 2 / h x) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (C.pi x * h x))
    (fun x => Real.sqrt (C.pi x / h x) * f x)
  have e1 : ∑ x, Real.sqrt (C.pi x * h x) * (Real.sqrt (C.pi x / h x) * f x) = C.E f := by
    refine sum_congr rfl fun x _ => ?_
    have h1 := C.pi_pos x
    have h2 := hh x
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      show C.pi x * h x * (C.pi x / h x) = C.pi x ^ 2 by field_simp, Real.sqrt_sq h1.le]
  have e2 : ∑ x, Real.sqrt (C.pi x * h x) ^ 2 = C.E h :=
    sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (C.pi_pos x).le (hh x).le)
  have e3 : ∑ x, (Real.sqrt (C.pi x / h x) * f x) ^ 2 = C.E (fun x => f x ^ 2 / h x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (C.pi_pos x).le (hh x).le)]
    ring
  rw [e1, e2, e3] at this
  exact this

theorem IsHit.good (hm : C.IsHit m) (hK : C.kemeny m = 1) : C.Good fun z => 1 + C.far m z := by
  have hpos : ∀ z, 1 ≤ 1 + C.far m z := fun z => by linarith [hm.far_nonneg z]
  have hmean : C.E (fun z => 1 + C.far m z) = 2 := by
    rw [C.E_add, C.E_const, show C.E (fun z => C.far m z) = C.E (C.far m) from rfl, hm.E_far, hK]
    norm_num
  refine ⟨hpos, hmean, fun f z hz => ?_, fun b hb f z => ?_⟩
  · have h1 := hm.eval z f
    have h2 := hm.var_le f
    rw [hK] at h2
    rw [hz] at h1
    nlinarith
  · have h1 := hm.eval z f
    have h2 := C.sq_E_mul_le (fun x => lt_of_lt_of_le one_pos (hpos x)) f
    rw [hmean] at h2
    have h3 := C.form_nonneg f
    have h4 := hm.far_nonneg z
    set D := C.E (fun x => f x * C.L f x)
    set W := C.E (fun x => f x ^ 2 / (1 + C.far m x)) with hW
    have h5 : 0 ≤ W := C.E_nonneg fun x => div_nonneg (sq_nonneg _) (by linarith [hpos x])
    set a := C.far m z
    set μ := C.E f
    -- `f z = (f z - μ) + μ`, with `(f z - μ)² ≤ a D` and `μ² ≤ 2 W`
    have h6 : f z ^ 2 ≤ (Real.sqrt (a * D) + Real.sqrt (2 * W)) ^ 2 := by
      have e1 : |f z - μ| ≤ Real.sqrt (a * D) := Real.abs_le_sqrt h1
      have e2 : |μ| ≤ Real.sqrt (2 * W) := Real.abs_le_sqrt h2
      rw [← sq_abs (f z)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |f z| = |(f z - μ) + μ| := by ring_nf
        _ ≤ |f z - μ| + |μ| := abs_add_le _ _
        _ ≤ _ := add_le_add e1 e2
    have h7 : (Real.sqrt (a * D) + Real.sqrt (2 * W)) ^ 2 ≤ (a + 2 / b) * (D + b * W) := by
      have e1 : Real.sqrt (a * D) = Real.sqrt a * Real.sqrt D := Real.sqrt_mul h4 D
      have e2 : Real.sqrt (2 * W) = Real.sqrt (2 / b) * Real.sqrt (b * W) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      have s1 := Real.sq_sqrt h4
      have s2 := Real.sq_sqrt h3
      have s3 := Real.sq_sqrt (show 0 ≤ 2 / b by positivity)
      have s4 := Real.sq_sqrt (show 0 ≤ b * W by positivity)
      rw [e1, e2, ← s1, ← s2, ← s3, ← s4]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
      nlinarith [sq_nonneg (Real.sqrt a * Real.sqrt (b * W) - Real.sqrt (2 / b) * Real.sqrt D)]
    have h8 : 1 + a - 1 + 2 / b = a + 2 / b := by ring
    rw [h8]
    exact h6.trans h7

end Rev

end Coal
