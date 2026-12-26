module

public import Coal.TwoWalks

/-!
**A walk from any place and an independent walk from the reversible law meet within Kemeny's
constant**, in the mean.  (`Coal.BestPossible` shows that the constant `1` can't be improved.)  If
the first walk starts from a law `μ` instead of a place, there is a bound in terms of the smallest
value of the function `γ` with `L γ = μ / π - 1` and mean `0`.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Rev

variable {C : Rev V} {m M : V → V → ℝ}

/-- The Dirichlet form of `f + c g`. -/
theorem form_expand (C : Rev V) (c : ℝ) (f g : V → ℝ) :
    C.E (fun x => (f x + c * g x) * C.L (fun y => f y + c * g y) x) =
      C.E (fun x => f x * C.L f x) + 2 * c * C.E (fun x => g x * C.L f x) +
        c ^ 2 * C.E (fun x => g x * C.L g x) := by
  have e : C.E (fun x => (f x + c * g x) * C.L (fun y => f y + c * g y) x) =
      C.E (fun x => f x * C.L f x) + c * C.E (fun x => f x * C.L g x) +
        (c * C.E (fun x => g x * C.L f x) + c ^ 2 * C.E (fun x => g x * C.L g x)) := by
    rw [← C.E_smul, ← C.E_smul, ← C.E_smul, ← C.E_add, ← C.E_add, ← C.E_add]
    congr 1
    funext x
    rw [C.L_add, C.L_smul]
    ring
  rw [e, C.form_symm f g]
  ring

/-- If `f` is cut off at the height `c`, its increments get smaller and keep their signs. -/
theorem form_cut_le (C : Rev V) (f : V → ℝ) (c : ℝ) :
    C.E (fun x => min (f x) c * C.L (fun a => min (f a) c) x) ≤
      C.E fun x => min (f x) c * C.L f x := by
  have h1 := C.two_mul_form (fun x => min (f x) c) fun x => min (f x) c
  have h2 := C.two_mul_form (fun x => min (f x) c) f
  have h3 : ∑ x, ∑ y, C.pi x * C.q x y *
        ((min (f x) c - min (f y) c) * (min (f x) c - min (f y) c)) ≤
      ∑ x, ∑ y, C.pi x * C.q x y * ((min (f x) c - min (f y) c) * (f x - f y)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.pi_pos x).le (C.q_nonneg x y))
    rcases le_total (f x) c with h | h <;> rcases le_total (f y) c with h' | h'
    · rw [min_eq_left h, min_eq_left h']
    · rw [min_eq_left h, min_eq_right h']
      nlinarith
    · rw [min_eq_right h, min_eq_left h']
      nlinarith
    · rw [min_eq_right h, min_eq_right h', sub_self, zero_mul, zero_mul]
  linarith

omit [DecidableEq V] in
theorem E_comm (C : Rev V) (f : V → V → ℝ) :
    C.E (fun y => C.E fun x => f x y) = C.E fun x => C.E fun y => f x y := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- `far m y - m x y`, the kernel of the inverse of `L`. -/
noncomputable def green (C : Rev V) (m : V → V → ℝ) (x y : V) : ℝ := C.far m y - m x y

theorem IsHit.green_symm (hm : C.IsHit m) (x y : V) : C.green m x y = C.green m y x := by
  have h1 := hm.form_eq y fun v => m v x
  have h2 := hm.form_eq x fun v => m v y
  rw [C.form_symm] at h1
  unfold green far
  linarith

/-- Integration against the kernel. -/
theorem IsHit.form_green (hm : C.IsHit m) (f : V → ℝ) (y : V) :
    C.E (fun x => f x * C.L (fun a => C.green m a y) x) = f y - C.E f := by
  have h1 : (fun x => f x * C.L (fun a => C.green m a y) x) =
      fun x => (-1) * (f x * C.L (fun a => m a y) x) := by
    funext x
    have h2 : C.L (fun a => C.green m a y) x = -C.L (fun a => m a y) x := by
      unfold L green
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [h2]
    ring
  rw [h1, C.E_smul, hm.form_eq y f]
  ring

omit [DecidableEq V] in
theorem E_green (C : Rev V) (m : V → V → ℝ) (y : V) : C.E (fun x => C.green m x y) = 0 := by
  unfold green far E
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, C.pi_sum, one_mul, sub_self]

omit [DecidableEq V] in
theorem IsHit.green_diag (hm : C.IsHit m) (x : V) : C.green m x x = C.far m x := by
  unfold green
  rw [hm.diag, sub_zero]

/-- The sum of the mean meeting time and half the kernel is harmonic off the diagonal. -/
theorem IsMeet.L_add_green (hM : C.IsMeet M) (hm : C.IsHit m) (x y : V) :
    C.L (fun a => M a y + 1 / 2 * C.green m a y) x +
      C.L (fun b => M b x + 1 / 2 * C.green m b x) y =
        if x = y then (1 - C.meetDensity M x) / C.pi x else 0 := by
  have h1 : ∀ x y, C.L (fun a => C.green m a y) x = -(1 - (if x = y then 1 else 0) / C.pi y) := by
    intro x y
    rw [← hm.L_eq y x]
    unfold L green
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [C.L_add, C.L_add, C.L_smul, C.L_smul, h1, h1]
  by_cases h : x = y
  · subst h
    have h2 : C.L (fun a => M a x) x = -∑ a, C.q x a * M a x := by
      simp only [L, hM.diag, zero_sub, mul_neg, sum_neg_distrib]
    have h3 := C.pi_pos x
    simp only [ite_true]
    rw [h2]
    unfold meetDensity
    field_simp
    ring
  · have h2 := hM.step x y h
    rw [show (fun b => M x b) = fun b => M b x from funext fun b => hM.symm x b] at h2
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), zero_div, zero_div]
    linarith

/-- For a symmetric function of two places. -/
theorem IsMeet.form_add_green (hM : C.IsMeet M) (hm : C.IsHit m) {f : V → V → ℝ}
    (hf : ∀ x y, f x y = f y x) :
    2 * C.E (fun y => C.E fun x => f x y * C.L (fun a => M a y + 1 / 2 * C.green m a y) x) =
      C.E fun x => (1 - C.meetDensity M x) * f x x := by
  have h1 : C.E (fun y => C.E fun x => f x y * C.L (fun a => M a y + 1 / 2 * C.green m a y) x) =
      C.E fun y => C.E fun x => f x y * C.L (fun b => M b x + 1 / 2 * C.green m b x) y := by
    rw [C.E_comm fun x y => f x y * C.L (fun b => M b x + 1 / 2 * C.green m b x) y]
    refine congrArg C.E (funext fun x => congrArg C.E (funext fun y => ?_))
    rw [hf]
  have h2 : 2 * C.E (fun y => C.E fun x =>
        f x y * C.L (fun a => M a y + 1 / 2 * C.green m a y) x) =
      C.E fun y => C.E fun x => f x y *
        (if x = y then (1 - C.meetDensity M x) / C.pi x else 0) := by
    rw [two_mul]
    nth_rewrite 2 [h1]
    rw [← C.E_add]
    refine congrArg C.E (funext fun y => ?_)
    rw [← C.E_add]
    refine congrArg C.E (funext fun x => ?_)
    rw [← mul_add, hM.L_add_green hm]
  rw [h2]
  refine congrArg C.E (funext fun y => ?_)
  unfold E
  rw [sum_eq_single y]
  · have := C.pi_pos y
    simp only [ite_true]
    field_simp
  · intro x _ hx
    beta_reduce
    rw [ite_eq_right hx]
    ring
  · exact fun h => absurd (mem_univ y) h

/-- What the meeting place has to do with the mean meeting time of two walks from the reversible law
(the identity in Proposition 4.1 of the paper). -/
theorem IsMeet.E_density_far (hM : C.IsMeet M) (hm : C.IsHit m) :
    C.E (fun x => C.meetDensity M x * C.far m x) = 2 * C.E (C.oneSided M) := by
  have h1 := hM.form_add_green hm (f := C.green m) hm.green_symm
  have h2 : ∀ y, C.E (fun x => C.green m x y *
      C.L (fun a => M a y + 1 / 2 * C.green m a y) x) =
        1 / 2 * C.far m y + (-1) * C.oneSided M y := by
    intro y
    have e : (fun x => C.green m x y * C.L (fun a => M a y + 1 / 2 * C.green m a y) x) =
        fun x => C.green m x y * C.L (fun a => M a y) x +
          1 / 2 * (C.green m x y * C.L (fun a => C.green m a y) x) := by
      funext x
      rw [C.L_add, C.L_smul]
      ring
    have h3 : C.E (fun x => M x y) = C.oneSided M y := by
      unfold oneSided
      exact congrArg C.E (funext fun x => hM.symm x y)
    rw [e, C.E_add, C.E_smul, C.form_symm, hm.form_green, hm.form_green, C.E_green, hM.diag, h3,
      hm.green_diag]
    ring
  simp only [h2, hm.green_diag] at h1
  rw [C.E_add, C.E_smul, C.E_smul, show C.E (fun y => C.far m y) = C.kemeny m from hm.E_far,
    show C.E (fun y => C.oneSided M y) = C.E (C.oneSided M) from rfl,
    show (fun x => (1 - C.meetDensity M x) * C.far m x) =
      fun x => C.far m x - C.meetDensity M x * C.far m x from funext fun x => by ring,
    C.E_sub, show C.E (fun x => C.far m x) = C.kemeny m from hm.E_far] at h1
  linarith

/-- **One walk from a law `μ`, one from the reversible law** (Proposition 4.3 of the paper).  Here
`γ` is the function with mean `0` and `L γ = μ / π - 1`. -/
theorem IsMeet.sum_oneSided_le (hM : C.IsMeet M) (hm : C.IsHit m) {μ γ : V → ℝ}
    (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hγ : ∀ x, C.L γ x = μ x / C.pi x - 1)
    (hE : C.E γ = 0) :
    ∑ x, μ x * C.oneSided M x ≤
      C.kemeny m / 2 - 1 / 2 * C.E fun y => C.E fun x => min (γ x) (γ y) := by
  -- the mean for `μ` in terms of the law of the meeting place
  have hμ : ∀ f : V → ℝ, C.E (fun x => f x * C.L γ x) = ∑ x, μ x * f x - C.E f := by
    intro f
    unfold E
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := C.pi_pos x
    beta_reduce
    rw [hγ]
    field_simp
  have h2 : ∑ x, μ x * C.oneSided M x =
      C.E (C.oneSided M) - C.E fun x => C.meetDensity M x * γ x := by
    have e1 := hμ (C.oneSided M)
    rw [C.form_symm, show (fun x => γ x * C.L (C.oneSided M) x) =
      fun x => γ x - C.meetDensity M x * γ x from funext fun x => by rw [hM.L_oneSided]; ring,
      C.E_sub, show C.E (fun x => γ x) = 0 from hE] at e1
    linarith
  -- the test function
  let f : V → V → ℝ := fun x y => min (γ x) (γ y)
  have hf : ∀ x y, f x y = f y x := fun x y => min_comm _ _
  let w : V → V → ℝ := fun x y => M x y + 1 / 2 * C.green m x y
  have hw : ∀ x y, w x y = w y x := fun x y => by
    change M x y + 1 / 2 * C.green m x y = M y x + 1 / 2 * C.green m y x
    rw [hM.symm, hm.green_symm]
  have h3 : 2 * C.E (fun y => C.E fun x => f x y * C.L (fun a => w a y) x) =
      -C.E fun x => C.meetDensity M x * γ x := by
    rw [hM.form_add_green hm hf, show (fun x => (1 - C.meetDensity M x) * f x x) =
      fun x => γ x - C.meetDensity M x * γ x from funext fun x => by
        change (1 - C.meetDensity M x) * min (γ x) (γ x) = _
        rw [min_self]
        ring, C.E_sub, show C.E (fun x => γ x) = 0 from hE]
    ring
  have h4 : 2 * C.E (fun y => C.E fun x => w x y * C.L (fun a => w a y) x) =
      C.kemeny m / 2 - C.E (C.oneSided M) := by
    rw [hM.form_add_green hm hw, show (fun x => (1 - C.meetDensity M x) * w x x) =
      fun x => 1 / 2 * C.far m x + (-(1 / 2)) * (C.meetDensity M x * C.far m x) from
        funext fun x => by
          change (1 - C.meetDensity M x) * (M x x + 1 / 2 * C.green m x x) = _
          rw [hM.diag, hm.green_diag]
          ring, C.E_add, C.E_smul, C.E_smul, hM.E_density_far hm,
      show C.E (fun x => C.far m x) = C.kemeny m from hm.E_far]
    ring
  have h5 : C.E (fun y => C.E fun x => f x y * C.L (fun a => f a y) x) ≤
      -C.E fun y => C.E fun x => f x y := by
    have e1 : ∀ y, C.E (fun x => f x y * C.L (fun a => f a y) x) ≤ γ y - C.E fun x => f x y := by
      intro y
      refine (C.form_cut_le γ (γ y)).trans ?_
      rw [hμ fun x => min (γ x) (γ y)]
      have e2 : ∑ x, μ x * min (γ x) (γ y) ≤ ∑ x, μ x * γ y :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (h0 x)
      rw [← sum_mul, h1, one_mul] at e2
      linarith
    have e3 := C.E_mono e1
    rw [C.E_sub, show C.E (fun y => γ y) = 0 from hE] at e3
    linarith
  -- complete the square
  have h6 : 0 ≤ C.E fun y => (C.E (fun x => w x y * C.L (fun a => w a y) x) +
      (-1) * C.E (fun x => f x y * C.L (fun a => w a y) x)) +
        1 / 4 * C.E (fun x => f x y * C.L (fun a => f a y) x) := by
    refine C.E_nonneg fun y => ?_
    have e1 := C.form_nonneg fun x => w x y + (-(1 / 2)) * f x y
    rw [C.form_expand] at e1
    linarith
  rw [C.E_add, C.E_add, C.E_smul, C.E_smul] at h6
  change _ ≤ C.kemeny m / 2 - 1 / 2 * C.E fun y => C.E fun x => f x y
  linarith

/-- If `γ ≥ -t`, the mean meeting time is at most `(K + t) / 2`. -/
theorem IsMeet.sum_oneSided_le' (hM : C.IsMeet M) (hm : C.IsHit m) {μ γ : V → ℝ} {t : ℝ}
    (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hγ : ∀ x, C.L γ x = μ x / C.pi x - 1)
    (hE : C.E γ = 0) (ht : ∀ x, -t ≤ γ x) :
    ∑ x, μ x * C.oneSided M x ≤ (C.kemeny m + t) / 2 := by
  have h2 := hM.sum_oneSided_le hm h0 h1 hγ hE
  have h3 : C.E (fun _ => C.E fun _ => -t) ≤ C.E fun y => C.E fun x => min (γ x) (γ y) :=
    C.E_mono fun y => C.E_mono fun x => le_min (ht x) (ht y)
  rw [C.E_const, C.E_const] at h3
  linarith

/-- **One walk from a place `a`, one from the reversible law** (Proposition 4.3 of the paper). -/
theorem IsMeet.oneSided_le_half_add (hM : C.IsMeet M) (hm : C.IsHit m) (a : V) :
    C.oneSided M a ≤ C.kemeny m / 2 + 1 / 4 * C.E fun y => C.E fun x => |m x a - m y a| := by
  have h1 := hM.sum_oneSided_le hm (μ := fun x => if x = a then 1 else 0)
    (γ := fun x => C.green m x a) (fun x => by split_ifs <;> norm_num) (by simp) (fun x => ?_)
    (C.E_green m a)
  · have h2 : (fun y => C.E fun x => min (C.green m x a) (C.green m y a)) =
        fun y => 1 / 2 * C.green m y a + (-(1 / 2)) * C.E fun x => |m x a - m y a| := by
      funext y
      have e : (fun x => min (C.green m x a) (C.green m y a)) = fun x =>
          1 / 2 * C.green m x a + (1 / 2 * C.green m y a + (-(1 / 2)) * |m x a - m y a|) := by
        funext x
        unfold green
        rcases le_total (m x a) (m y a) with h | h
        · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]
          ring
      rw [e, C.E_add, C.E_smul, C.E_green, C.E_add, C.E_const, C.E_smul]
      ring
    rw [h2, C.E_add, C.E_smul, C.E_smul, C.E_green] at h1
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h1
    linarith
  · have h2 : C.L (fun x => C.green m x a) x = -C.L (fun b => m b a) x := by
      unfold L green
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [h2, hm.L_eq a x]
    by_cases h : x = a
    · subst h
      simp
    · simp [h]

theorem IsHit.neg_kemeny_le_green (hm : C.IsHit m) (hC : C.Irreducible) (x y : V) :
    -C.kemeny m ≤ C.green m x y := by
  have := hm.le_kemeny_add_far hC x y
  unfold green
  linarith

theorem IsHit.kemeny_pos [Nontrivial V] (hm : C.IsHit m) (hC : C.Irreducible) : 0 < C.kemeny m := by
  obtain ⟨x, z, hxz⟩ := exists_pair_ne V
  have h0 : ∀ x z, 0 ≤ m x z := hm.nonneg hC
  have h1 : 0 < m x z := by
    refine lt_of_le_of_ne (h0 x z) fun h => ?_
    have h2 := hm.step x z hxz
    unfold L at h2
    have h3 : ∑ y, C.q x y * (m x z - m y z) ≤ 0 := by
      rw [← h]
      exact sum_nonpos fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos (C.q_nonneg x y) (by linarith [h0 y z])
    linarith
  unfold kemeny
  have h2 : ∀ x z, 0 ≤ C.pi x * C.pi z * m x z := fun x z =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)
  refine sum_pos' (fun x _ => sum_nonneg fun z _ => h2 x z) ⟨x, mem_univ x, ?_⟩
  exact sum_pos' (fun z _ => h2 x z) ⟨z, mem_univ z, mul_pos (mul_pos (C.pi_pos x) (C.pi_pos z)) h1⟩

/-- The mean of the absolute differences is less than twice Kemeny's constant. -/
theorem IsHit.E_abs_lt [Nontrivial V] (hm : C.IsHit m) (hC : C.Irreducible) (a : V) :
    C.E (fun y => C.E fun x => |m x a - m y a|) < 2 * C.kemeny m := by
  have hK := hm.kemeny_pos hC
  have h1 : ∀ x y, |m x a - m y a| ≤ C.green m x a + C.green m y a + 2 * C.kemeny m := by
    intro x y
    have e1 := hm.neg_kemeny_le_green hC x a
    have e2 := hm.neg_kemeny_le_green hC y a
    have e3 : m x a - m y a = C.green m y a - C.green m x a := by
      unfold green
      ring
    rw [e3, abs_le]
    constructor <;> linarith
  have h2 : C.E (fun y => C.E fun x => C.green m x a + C.green m y a + 2 * C.kemeny m) =
      2 * C.kemeny m := by
    have e : ∀ y, C.E (fun x => C.green m x a + C.green m y a + 2 * C.kemeny m) =
        C.green m y a + 2 * C.kemeny m := fun y => by
      rw [C.E_add, C.E_add, C.E_green, C.E_const, C.E_const, zero_add]
    simp only [e]
    rw [C.E_add, C.E_green, C.E_const, zero_add]
  rw [← h2]
  unfold E
  refine sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h1 x y) (C.pi_pos x).le) (C.pi_pos y).le) ⟨a, mem_univ a, ?_⟩
  refine mul_lt_mul_of_pos_left (sum_lt_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (h1 x a) (C.pi_pos x).le) ⟨a, mem_univ a, ?_⟩) (C.pi_pos a)
  refine mul_lt_mul_of_pos_left ?_ (C.pi_pos a)
  beta_reduce
  rw [sub_self, abs_zero, hm.green_diag]
  have := hm.far_nonneg a
  linarith

/-- **One walk from any place, one from the reversible law**: less than Kemeny's constant. -/
theorem IsMeet.oneSided_lt [Nontrivial V] (hM : C.IsMeet M) (hm : C.IsHit m) (hC : C.Irreducible)
    (a : V) : C.oneSided M a < C.kemeny m := by
  have h1 := hM.oneSided_le_half_add hm a
  have h2 := hm.E_abs_lt hC a
  linarith

end Rev

/-! ### The random processes -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **One walk from any place, one from the reversible law** (Proposition 4.3 of the paper).  For
every finite reversible chain with at least two places and a finite Kemeny constant, the mean time
until two independent walks meet, one started at `x` and the other from the reversible law, is less
than Kemeny's constant. -/
theorem oneSided_mergeTime_lt [Nontrivial V] (C : Rev V) (h : kemenyTime C ≠ ∞) (x : V) :
    ∑ y, ENNReal.ofReal (C.pi y) * mergeTime C {x, y} < kemenyTime C := by
  have hC := irreducible_of_kemeny h
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  rw [ofReal_E hfin, kemenyTime_eq_ofReal hm hC]
  exact (ENNReal.ofReal_lt_ofReal_iff (hm.kemeny_pos hC)).2 ((isMeet hC).oneSided_lt hm hC x)

/-- The sharper bound of the same proposition, with the mean hitting times of `x`. -/
theorem oneSided_mergeTime_le_half_add (C : Rev V) (hC : C.Irreducible) (x : V) :
    ∑ y, ENNReal.ofReal (C.pi y) * mergeTime C {x, y} ≤ kemenyTime C / 2 +
      ENNReal.ofReal (1 / 4 * ∑ y, C.pi y * ∑ z, C.pi z *
        |(hitTime C z x).toReal - (hitTime C y x).toReal|) := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  have h0 : ∀ x z, 0 ≤ m x z := hm.nonneg hC
  have h1 := (isMeet hC).oneSided_le_half_add hm x
  have h2 : ∀ z, (hitTime C z x).toReal = m z x := fun z => by
    unfold hitTime
    rw [meanHit_walk hC hm, ENNReal.toReal_ofReal (h0 z x)]
  have h3 : 0 ≤ C.kemeny m := sum_nonneg fun x _ => sum_nonneg fun z _ =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)
  simp only [h2]
  rw [ofReal_E hfin, kemenyTime_eq_ofReal hm hC, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos two_pos,
    ← ENNReal.ofReal_add (by linarith) (mul_nonneg (by norm_num) (sum_nonneg fun y _ =>
      mul_nonneg (C.pi_pos y).le (sum_nonneg fun z _ =>
        mul_nonneg (C.pi_pos z).le (abs_nonneg _))))]
  exact ENNReal.ofReal_le_ofReal h1

end Coal
