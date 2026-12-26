module

public import Coal.Levels

/-!
The survival bounds `u j`.  A walker is hunted by one walker for time `30`, then by about
`4 * 2 ^ j / d j` walkers for time `(29 / 10) * d j`, for `j = 1, 2, …`.  Time runs in steps of
length `δ`.  With `γ = 1 / 7300`:

* `u 0 ≤ γ`, and `u j ≤ γ * (d j / 4 + EE j)`;
* the mean of `u j` is at most `(34 / 5) * γ * d j ^ 2 / 2 ^ j`.
-/

@[expose] public section

open Finset

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V) (h : V → ℝ)

/-- The total rate at which the walk leaves `x`. -/
noncomputable def out (x : V) : ℝ := ∑ y, C.q x y

/-- One step of length `δ` for the operator `D b`. -/
noncomputable def M (δ b : ℝ) : Module.End ℝ (V → ℝ) := 1 - δ • C.D h b

variable {C h} {δ b : ℝ}

theorem M_apply (f : V → ℝ) (x : V) : C.M h δ b f x = f x - δ * C.D h b f x := rfl

theorem M_eq (f : V → ℝ) (x : V) : C.M h δ b f x =
    (1 - δ * (C.out x + b / h x)) * f x + δ * ∑ y, C.q x y * f y := by
  have : C.L f x = C.out x * f x - ∑ y, C.q x y * f y := by
    unfold L out
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [M_apply, D_apply, this]
  ring

theorem Good.M_mono (hg : C.Good h) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hs : ∀ x, δ * (C.out x + b) ≤ 1)
    {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) : C.M h δ b f x ≤ C.M h δ b g x := by
  rw [M_eq, M_eq]
  have h1 : b / h x ≤ b := div_le_self hb (hg.one_le x)
  have h2 : 0 ≤ 1 - δ * (C.out x + b / h x) := by
    have := mul_le_mul_of_nonneg_left h1 hδ
    have := hs x
    linarith
  have h3 : ∑ y, C.q x y * f y ≤ ∑ y, C.q x y * g y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg y) (C.q_nonneg x y)
  have h4 := mul_le_mul_of_nonneg_left (hfg x) h2
  have h5 := mul_le_mul_of_nonneg_left h3 hδ
  linarith

theorem Good.M_pow_mono (hg : C.Good h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hs : ∀ x, δ * (C.out x + b) ≤ 1) (n : ℕ) {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) :
    (C.M h δ b ^ n) f x ≤ (C.M h δ b ^ n) g x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
    rw [pow_succ']
    exact hg.M_mono hδ hb hs ih x

theorem Good.M_pow_nonneg (hg : C.Good h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hs : ∀ x, δ * (C.out x + b) ≤ 1) (n : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ (C.M h δ b ^ n) f x := by
  have h1 := hg.M_pow_mono hδ hb hs n (f := 0) (g := f) hf x
  rwa [map_zero] at h1

theorem D_M_pow (n : ℕ) (f : V → ℝ) :
    C.D h b ((C.M h δ b ^ n) f) = (C.M h δ b ^ n) (C.D h b f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : ∀ g, C.D h b (C.M h δ b g) = C.M h δ b (C.D h b g) := by
      intro g
      have e1 : C.M h δ b g = g - δ • C.D h b g := rfl
      have e2 : C.M h δ b (C.D h b g) = C.D h b g - δ • C.D h b (C.D h b g) := rfl
      rw [e1, e2, map_sub, map_smul]
    rw [pow_succ']
    change C.D h b (C.M h δ b ((C.M h δ b ^ n) f)) = C.M h δ b ((C.M h δ b ^ n) (C.D h b f))
    rw [h1, ih]

theorem E_M (f : V → ℝ) : C.E (C.M h δ b f) = C.E f - δ * b * C.E (fun x => f x / h x) := by
  have h1 : C.E (C.D h b f) = b * C.E (fun x => f x / h x) := by
    have : C.E (C.D h b f) = C.E (fun x => C.L f x + b * (f x / h x)) := rfl
    rw [this, C.E_add, C.E_smul, show C.E (fun x => C.L f x) = C.E (C.L f) from rfl, C.E_L, zero_add]
  have h2 : C.E (C.M h δ b f) = C.E (fun x => f x - δ * C.D h b f x) := rfl
  rw [h2, C.E_sub, C.E_smul, show C.E (fun x => C.D h b f x) = C.E (C.D h b f) from rfl, h1]
  ring

/-- During one interval the bound decreases from step to step. -/
theorem Good.M_pow_succ_le (hg : C.Good h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hs : ∀ x, δ * (C.out x + b) ≤ 1) {f : V → ℝ} (hD : ∀ x, 0 ≤ C.D h b f x) (n : ℕ) (x : V) :
    (C.M h δ b ^ (n + 1)) f x ≤ (C.M h δ b ^ n) f x := by
  rw [pow_succ']
  change C.M h δ b ((C.M h δ b ^ n) f) x ≤ _
  rw [M_apply, D_M_pow]
  have := mul_nonneg hδ (hg.M_pow_nonneg hδ hb hs n hD x)
  linarith

/-- The mean loses at least `n * δ * b * E (u / h)`. -/
theorem Good.mean_loss (hg : C.Good h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hs : ∀ x, δ * (C.out x + b) ≤ 1) {f : V → ℝ} (hD : ∀ x, 0 ≤ C.D h b f x) (n : ℕ) :
    n * δ * b * C.E (fun x => (C.M h δ b ^ n) f x / h x) + C.E ((C.M h δ b ^ n) f) ≤ C.E f := by
  have key : ∀ F : ℕ → V → ℝ, (∀ n, F (n + 1) = C.M h δ b (F n)) → (∀ n x, F (n + 1) x ≤ F n x) →
      ∀ n : ℕ, n * δ * b * C.E (fun x => F n x / h x) + C.E (F n) ≤ C.E (F 0) := by
    intro F hF hF2 n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : C.E (F (n + 1)) = C.E (F n) - δ * b * C.E (fun x => F n x / h x) := by
        rw [hF]
        exact E_M _
      have h2 : C.E (fun x => F (n + 1) x / h x) ≤ C.E (fun x => F n x / h x) :=
        C.E_mono fun x => div_le_div_of_nonneg_right (hF2 n x) (hg.pos x).le
      have h3 : 0 ≤ ((n : ℝ) + 1) * δ * b := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      rw [h1]
      push_cast
      linarith
  exact key (fun n => (C.M h δ b ^ n) f) (fun n => by rw [pow_succ']; rfl)
    (fun n x => hg.M_pow_succ_le hδ hb hs hD n x) n

/-! ### The first interval: one hunter for time `30` -/

theorem Good.first_interval (hg : C.Good h) (hδ : 0 < δ) (hs : ∀ x, δ * (C.out x + 1) ≤ 1) {n : ℕ}
    (hn : 30 ≤ n * δ) (x : V) : (C.M h δ 1 ^ n) (fun _ => 1) x ≤ 1 / 7300 := by
  have hout : 0 ≤ C.out x := sum_nonneg fun y _ => C.q_nonneg x y
  have hδ1 : δ ≤ 1 := by nlinarith [hs x]
  set v := C.R h 1 (fun _ => 1) with hv
  have h1 : ∀ m : ℕ, ∀ x, (C.M h δ 1 ^ m) v x ≤ (1 - δ / 3) ^ m * v x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ']
      change C.M h δ 1 ((C.M h δ 1 ^ m) v) x ≤ _
      have e1 := hg.M_mono hδ.le zero_le_one hs (g := (1 - δ / 3) ^ m • v) (fun x => ih x) x
      refine e1.trans ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, M_apply, hv, D_R one_pos hg.pos, ← hv, pow_succ,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
      have := hg.R_one_le x
      nlinarith
  have h2 := hg.M_pow_mono hδ.le zero_le_one hs n (f := fun _ => 1) (g := v)
    (fun x => hg.one_le_R_one x) x
  have h3 : (1 - δ / 3) ^ n ≤ Real.exp (-10) := by
    calc (1 - δ / 3) ^ n ≤ Real.exp (-(δ / 3)) ^ n := by
          refine pow_le_pow_left₀ (by linarith) ?_ n
          have := Real.add_one_le_exp (-(δ / 3))
          linarith
      _ = Real.exp (n * -(δ / 3)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-10) ≤ 1 / 21900 := by
    have e1 : (2.718 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) 10
    have e2 : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [Real.exp_neg, e2]
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) e1)
  have h5 : 0 ≤ v x := R_nonneg one_pos hg.pos (fun _ => zero_le_one) x
  have h6 := hg.R_one_le x
  calc (C.M h δ 1 ^ n) (fun _ => 1) x ≤ (1 - δ / 3) ^ n * v x := h2.trans (h1 n x)
    _ ≤ 1 / 21900 * 3 := mul_le_mul (h3.trans h4) h6 h5 (by norm_num)
    _ = 1 / 7300 := by norm_num

end Rev

end Coal
