module

public import Coal.Survival

/-!
Finitely many independent walkers, one label `i : I` for each.  A configuration is a function
`x : I → V`, and `EI` is the mean when all walkers are independent with law `pi`.
-/

@[expose] public section

open Finset Function

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean of `F` when the walkers are independent with law `pi`. -/
noncomputable def EI (F : (I → V) → ℝ) : ℝ := ∑ x : I → V, (∏ i, C.pi (x i)) * F x

/-- Minus the generator of walker `i`. -/
noncomputable def LI (i : I) (F : (I → V) → ℝ) (x : I → V) : ℝ :=
  ∑ y, C.q (x i) y * (F x - F (update x i y))

omit [DecidableEq V] in
theorem weight_pos (x : I → V) : 0 < ∏ i, C.pi (x i) := prod_pos fun i _ => C.pi_pos _

omit [DecidableEq V] in
theorem weight_update (x : I → V) (i : I) (y : V) :
    (∏ k, C.pi (update x i y k)) * C.pi (x i) = (∏ k, C.pi (x k)) * C.pi y := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => C.pi (x k)) (mem_univ i)]
  have : ∏ k ∈ univ.erase i, C.pi (update x i y k) = ∏ k ∈ univ.erase i, C.pi (x k) :=
    prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this, update_self]
  ring

theorem EI_add (F G : (I → V) → ℝ) : C.EI (fun x => F x + G x) = C.EI F + C.EI G := by
  simp only [EI, mul_add, sum_add_distrib]

theorem EI_sub (F G : (I → V) → ℝ) : C.EI (fun x => F x - G x) = C.EI F - C.EI G := by
  simp only [EI, mul_sub, sum_sub_distrib]

theorem EI_smul (c : ℝ) (F : (I → V) → ℝ) : C.EI (fun x => c * F x) = c * C.EI F := by
  simp only [EI, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem EI_sum {κ : Type*} (s : Finset κ) (F : κ → (I → V) → ℝ) :
    C.EI (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, C.EI (F k) := by
  simp only [EI, mul_sum]
  exact sum_comm

theorem EI_mono {F G : (I → V) → ℝ} (h : ∀ x, F x ≤ G x) : C.EI F ≤ C.EI G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.weight_pos x).le

theorem EI_nonneg {F : (I → V) → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ C.EI F :=
  sum_nonneg fun x _ => mul_nonneg (C.weight_pos x).le (h x)

theorem EI_one : C.EI (fun _ : I → V => 1) = 1 := by
  simp only [EI, mul_one]
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset V)) fun _ y => C.pi y
  simp only [C.pi_sum, prod_const_one, Fintype.piFinset_univ] at h
  exact h.symm

theorem EI_const (c : ℝ) : C.EI (fun _ : I → V => c) = c := by
  have h := C.EI_smul c fun _ : I → V => 1
  simp only [mul_one, C.EI_one] at h
  exact h

/-- **Resampling** one walker does not change the mean. -/
theorem EI_resample (i : I) (F : (I → V) → ℝ) :
    C.EI F = C.EI fun x => C.E fun y => F (update x i y) := by
  have h1 : (C.EI fun x => C.E fun y => F (update x i y)) =
      ∑ p : (I → V) × V, (∏ k, C.pi (p.1 k)) * C.pi p.2 * F (update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    unfold EI E
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h2 : C.EI F = ∑ p : (I → V) × V, (∏ k, C.pi (p.1 k)) * C.pi p.2 * F p.1 := by
    rw [Fintype.sum_prod_type]
    unfold EI
    refine sum_congr rfl fun x _ => ?_
    have : ∑ y, (∏ k, C.pi (x k)) * C.pi y * F x = (∑ y, C.pi y) * ((∏ k, C.pi (x k)) * F x) := by
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by ring
    rw [this, C.pi_sum, one_mul]
  rw [h1, h2]
  have hinv : Involutive fun p : (I → V) × V => (update p.1 i p.2, p.1 i) := by
    intro p
    simp
  refine (Equiv.sum_comp hinv.toPerm _).symm.trans (sum_congr rfl fun p _ => ?_)
  change (∏ k, C.pi (update p.1 i p.2 k)) * C.pi (p.1 i) * F (update p.1 i p.2) = _
  rw [C.weight_update]

/-- Walker `i` alone, seen in one coordinate. -/
theorem LI_update (i : I) (F : (I → V) → ℝ) (x : I → V) (v : V) :
    C.LI i F (update x i v) = C.L (fun y => F (update x i y)) v := by
  unfold LI L
  simp only [update_self, update_idem]

theorem LI_symm (i : I) (F G : (I → V) → ℝ) :
    C.EI (fun x => F x * C.LI i G x) = C.EI (fun x => G x * C.LI i F x) := by
  rw [C.EI_resample i, C.EI_resample i (fun x => G x * C.LI i F x)]
  congr 1
  funext x
  simp only [C.LI_update]
  exact C.form_symm _ _

theorem LI_nonneg (i : I) (F : (I → V) → ℝ) : 0 ≤ C.EI (fun x => F x * C.LI i F x) := by
  rw [C.EI_resample i]
  refine C.EI_nonneg fun x => ?_
  simp only [C.LI_update]
  exact C.form_nonneg _

theorem EI_LI (i : I) (F : (I → V) → ℝ) : C.EI (C.LI i F) = 0 := by
  rw [C.EI_resample i]
  simp only [C.LI_update]
  have : ∀ x : I → V, (C.E fun y => C.L (fun y => F (update x i y)) y) = 0 := fun x => C.E_L _
  simp only [this]
  exact C.EI_const 0

/-- If `F` vanishes when walker `i` is at `z`, its square is controlled by the form of walker `i`. -/
theorem Good.LI_vanish {C : Rev V} {h : V → ℝ} (hg : C.Good h) (i : I) (z : V)
    {F : (I → V) → ℝ} (hF : ∀ x, x i = z → F x = 0) :
    C.EI (fun x => F x ^ 2) ≤ h z * C.EI (fun x => F x * C.LI i F x) := by
  rw [C.EI_resample i, C.EI_resample i (fun x => F x * C.LI i F x), ← C.EI_smul]
  refine C.EI_mono fun x => ?_
  simp only [C.LI_update]
  exact hg.vanish (fun y => F (update x i y)) z (hF _ (update_self _ _ _))

/-- The form of one walker is at most `2 * O` times the square, `O` a bound for the jump rates. -/
theorem form_le {O : ℝ} (hO : ∀ x, C.out x ≤ O) (f : V → ℝ) :
    C.E (fun x => f x * C.L f x) ≤ 2 * O * C.E (fun x => f x ^ 2) := by
  have h1 := C.two_mul_form f f
  have h2 : ∑ x, ∑ y, C.pi x * C.q x y * ((f x - f y) * (f x - f y)) ≤
      ∑ x, ∑ y, (C.pi x * C.q x y * (2 * f x ^ 2) + C.pi x * C.q x y * (2 * f y ^ 2)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.pi_pos x).le (C.q_nonneg x y))
    nlinarith [sq_nonneg (f x + f y)]
  have h3 : ∑ x, ∑ y, C.pi x * C.q x y * (2 * f x ^ 2) ≤ 2 * O * C.E (fun x => f x ^ 2) := by
    unfold E
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have e : ∑ y, C.pi x * C.q x y * (2 * f x ^ 2) = C.out x * (2 * (C.pi x * f x ^ 2)) := by
      unfold out
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (hO x)
      (mul_nonneg two_pos.le (mul_nonneg (C.pi_pos x).le (sq_nonneg (f x))))
    linarith
  have h4 : ∑ x, ∑ y, C.pi x * C.q x y * (2 * f y ^ 2) =
      ∑ x, ∑ y, C.pi x * C.q x y * (2 * f x ^ 2) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [C.rev]
  simp only [sum_add_distrib] at h2
  rw [h4] at h2
  linarith

theorem LI_le {O : ℝ} (hO : ∀ x, C.out x ≤ O) (i : I) (F : (I → V) → ℝ) :
    C.EI (fun x => F x * C.LI i F x) ≤ 2 * O * C.EI (fun x => F x ^ 2) := by
  rw [C.EI_resample i, C.EI_resample i (fun x => F x ^ 2), ← C.EI_smul]
  refine C.EI_mono fun x => ?_
  simp only [C.LI_update]
  exact C.form_le hO _

theorem LI_add (i : I) (F G : (I → V) → ℝ) (x : I → V) :
    C.LI i (fun x => F x + G x) x = C.LI i F x + C.LI i G x := by
  simp only [LI, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem LI_smul (i : I) (c : ℝ) (F : (I → V) → ℝ) (x : I → V) :
    C.LI i (fun x => c * F x) x = c * C.LI i F x := by
  simp only [LI, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Cauchy-Schwarz for the mean. -/
theorem EI_mul_sq_le (F G : (I → V) → ℝ) :
    C.EI (fun x => F x * G x) ^ 2 ≤ C.EI (fun x => F x ^ 2) * C.EI (fun x => G x ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun x : I → V => Real.sqrt (∏ i, C.pi (x i)) * F x)
    (fun x : I → V => Real.sqrt (∏ i, C.pi (x i)) * G x)
  have e1 : ∀ x : I → V, Real.sqrt (∏ i, C.pi (x i)) * F x * (Real.sqrt (∏ i, C.pi (x i)) * G x) =
      (∏ i, C.pi (x i)) * (F x * G x) := fun x => by
    have := Real.mul_self_sqrt (C.weight_pos x).le
    linear_combination (F x * G x) * this
  have e2 : ∀ (H : (I → V) → ℝ) (x : I → V), (Real.sqrt (∏ i, C.pi (x i)) * H x) ^ 2 =
      (∏ i, C.pi (x i)) * H x ^ 2 := fun H x => by
    rw [mul_pow, Real.sq_sqrt (C.weight_pos x).le]
  simp only [e1, e2] at h
  exact h

end Rev

end Coal
