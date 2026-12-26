module

public import Coal.Schedule

/-!
The later intervals of the schedule, and the resulting bounds on the number of survivors and on the
total time.
-/

@[expose] public section

open Finset

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V) (h : V → ℝ)

/-- The number of hunters in group `j`. -/
noncomputable def hunters : ℕ → ℕ
  | 0 => 1
  | j + 1 => ⌈4 * 2 ^ (j + 1) / C.d h (j + 1)⌉₊

/-- The number of steps of length `δ` for which group `j` hunts. -/
noncomputable def steps (δ : ℝ) : ℕ → ℕ
  | 0 => ⌈30 / δ⌉₊
  | j + 1 => ⌈29 / 10 * C.d h (j + 1) / δ⌉₊

/-- The bound for the probability of surviving groups `0, …, j`, as a function of the position. -/
noncomputable def u (δ : ℝ) : ℕ → V → ℝ
  | 0 => (C.M h δ 1 ^ C.steps h δ 0) fun _ => 1
  | j + 1 => (C.M h δ (C.hunters h (j + 1)) ^ C.steps h δ (j + 1)) (u δ j)

/-- The mean time spent at level `j` or higher by a walk with two hunters. -/
noncomputable def EE (j : ℕ) : V → ℝ := C.R h 2 fun x => if 2 ^ j ≤ h x then 1 else 0

variable {C h} {δ b : ℝ}

theorem Good.EE_nonneg (hg : C.Good h) (j : ℕ) (x : V) : 0 ≤ C.EE h j x :=
  R_nonneg two_pos hg.pos (fun _ => by split_ifs <;> norm_num) x

theorem Good.EE_step (hg : C.Good h) (j : ℕ) (x : V) :
    C.EE h j x ≤ C.EE h (j + 1) x + 2 * C.w h j := by
  have h1 : (fun x => if 2 ^ j ≤ h x then (1 : ℝ) else 0) =
      (fun x => if 2 ^ (j + 1) ≤ h x then (1 : ℝ) else 0) +
        fun x => if lev (h x) = j then 1 else 0 := by
    funext x
    have e1 := le_lev (hg.one_le x) j
    have e2 := le_lev (hg.one_le x) (j + 1)
    simp only [Pi.add_apply, ← e1, ← e2]
    split_ifs <;> first | omega | norm_num
  unfold EE
  rw [h1, R_add two_pos hg.pos, Pi.add_apply]
  have h2 : C.R h 2 (fun x => if lev (h x) = j then 1 else 0) x ≤ 2 * C.w h j := by
    rw [R_eq two_pos hg.pos]
    unfold w
    rw [show 2 * (1 / 2 * C.E fun x => if lev (h x) = j then h x else 0) =
      C.E fun x => if lev (h x) = j then h x else 0 by ring]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.pi_pos y).le
    have := hg.rho_le_right two_pos x y
    beta_reduce
    split_ifs
    · linarith
    · simp
  linarith

theorem Good.EE_high (hg : C.Good h) (j : ℕ) :
    2 ^ j * C.E (fun x => if 2 ^ j ≤ h x then C.EE h j x else 0) ≤ 4 * C.d h j ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (C.E_mono fun x => ?_) (by positivity)) (hg.pairs_le j)
  split_ifs with hx
  · unfold EE
    rw [R_eq two_pos hg.pos]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.pi_pos y).le
    have h1 := hg.rho_le_right two_pos x y
    have h2 := hg.rho_le_left two_pos x y
    by_cases hy : 2 ^ j ≤ h y
    · simp only [hy, hx, and_self, ite_true, mul_one]
      exact le_min (by linarith) (by linarith)
    · simp [hy]
  · refine C.E_nonneg fun y => ?_
    simp [hx]

/-! ### Pointwise bound in one interval -/

theorem Good.barrier (hg : C.Good h) {j : ℕ} (hb : 2 ≤ b) {α c : ℝ} (hc : 0 ≤ c)
    (hα : 2 ^ j ≤ b * α) (x : V) :
    c ≤ C.D h b (fun x => c * (α + C.EE h j x)) x := by
  have h1 : C.D h b (fun x => c * (α + C.EE h j x)) x =
      c * (b * α / h x + (C.D h 2 (C.EE h j) x + (b - 2) * (C.EE h j x / h x))) := by
    rw [D_apply, D_apply, C.L_smul, C.L_add (fun _ => α)]
    have : C.L (fun _ => α) x = 0 := by simp [L]
    rw [this]
    ring
  rw [h1]
  unfold EE
  rw [D_R two_pos hg.pos]
  have h2 : 0 ≤ (b - 2) * (C.R h 2 (fun x => if 2 ^ j ≤ h x then 1 else 0) x / h x) :=
    mul_nonneg (by linarith) (div_nonneg (hg.EE_nonneg j x) (hg.pos x).le)
  refine le_mul_of_one_le_right hc ?_
  have h3 : 1 ≤ b * α / h x + if 2 ^ j ≤ h x then 1 else 0 := by
    have hpos := hg.pos x
    split_ifs with hx
    · have : 0 ≤ b * α / h x := div_nonneg (le_trans (by positivity) hα) hpos.le
      linarith
    · rw [add_zero, one_le_div hpos]
      linarith
  linarith

theorem Good.pointwise (hg : C.Good h) (hδ : 0 ≤ δ) {j : ℕ} (hb : 2 ≤ b)
    (hs : ∀ x, δ * (C.out x + b) ≤ 1) {c a α : ℝ} (hc : 0 ≤ c) (ha : 2 ^ j ≤ b * a) {f : V → ℝ}
    (hf : ∀ x, f x ≤ c * (α + C.EE h j x)) (n : ℕ) (x : V) :
    (C.M h δ b ^ n) f x ≤ c * (max a (α - n * δ) + C.EE h j x) := by
  induction n generalizing x with
  | zero =>
    refine (hf x).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have : α - (0 : ℕ) * δ ≤ max a (α - (0 : ℕ) * δ) := le_max_right _ _
    push_cast at this ⊢
    linarith
  | succ n ih =>
    rw [pow_succ']
    change C.M h δ b ((C.M h δ b ^ n) f) x ≤ _
    set β := max a (α - n * δ) with hβ
    have h1 := hg.M_mono hδ (by linarith) hs ih x
    refine h1.trans ?_
    rw [M_apply]
    have h2 := hg.barrier (j := j) hb (α := β) hc
      (ha.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))) x
    have h3 := mul_le_mul_of_nonneg_left h2 hδ
    have h4 : β - δ ≤ max a (α - (n + 1 : ℕ) * δ) := by
      rw [hβ, sub_le_iff_le_add, max_le_iff]
      constructor
      · have := le_max_left a (α - (n + 1 : ℕ) * δ)
        linarith
      · have := le_max_right a (α - (n + 1 : ℕ) * δ)
        push_cast at this ⊢
        linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc
    linarith

/-! ### The mean in one interval -/

theorem Good.mean_interval (hg : C.Good h) {j : ℕ} {f g : V → ℝ} {c a S N : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hg0 : ∀ x, 0 ≤ g x) (hN : 0 < N)
    (hpt : ∀ x, g x ≤ c * (a + C.EE h j x)) (hloss : N * C.E (fun x => g x / h x) ≤ S)
    (_hf : C.E f = S) :
    2 ^ j * C.E g ≤ 2 ^ j * (2 ^ j * (S / N)) + c * (a * (2 * C.d h j) + 4 * C.d h j ^ 2) := by
  have h1 : C.E g ≤ 2 ^ j * C.E (fun x => g x / h x) +
      c * (a * C.E (fun x => if 2 ^ j ≤ h x then 1 else 0) +
        C.E (fun x => if 2 ^ j ≤ h x then C.EE h j x else 0)) := by
    rw [← C.E_smul, ← C.E_smul, ← C.E_add, ← C.E_smul, ← C.E_add]
    refine C.E_mono fun x => ?_
    have hpos := hg.pos x
    have h2 : 0 ≤ g x / h x := div_nonneg (hg0 x) hpos.le
    split_ifs with hx
    · have := hpt x
      have : (0 : ℝ) ≤ 2 ^ j * (g x / h x) := by positivity
      linarith
    · have h3 : g x = h x * (g x / h x) := by field_simp
      have h4 : h x * (g x / h x) ≤ 2 ^ j * (g x / h x) :=
        mul_le_mul_of_nonneg_right (not_le.1 hx).le h2
      linarith
  have h2 : C.E (fun x => g x / h x) ≤ S / N := by
    rw [le_div_iff₀ hN]
    linarith
  have h3 := hg.mass_le j
  have h4 := hg.EE_high j
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 hp.le
  have h6 := mul_le_mul_of_nonneg_left h3 ha
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h6 h4) hc
  have h8 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h5 _)) hp.le
  refine h8.trans ?_
  rw [mul_add]
  refine add_le_add_right ?_ _
  refine le_trans (le_of_eq (by ring)) h7

/-! ### The whole schedule -/

theorem Good.le_hunters (hg : C.Good h) (j : ℕ) :
    4 * 2 ^ (j + 1) ≤ (C.hunters h (j + 1) : ℝ) * C.d h (j + 1) := by
  have h1 : 4 * 2 ^ (j + 1) / C.d h (j + 1) ≤ (C.hunters h (j + 1) : ℝ) := Nat.le_ceil _
  rwa [div_le_iff₀ (hg.d_pos _)] at h1

theorem Good.hunters_le (hg : C.Good h) (j : ℕ) :
    (C.hunters h (j + 1) : ℝ) ≤ 4 * 2 ^ (j + 1) / C.d h (j + 1) + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (by positivity) (hg.d_pos _).le)).le

theorem Good.two_le_hunters (hg : C.Good h) (j : ℕ) : 2 ≤ (C.hunters h (j + 1) : ℝ) := by
  have h1 := hg.le_hunters j
  have h2 := hg.d_le_one (j + 1)
  have h3 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  have h4 : (C.hunters h (j + 1) : ℝ) * C.d h (j + 1) ≤ C.hunters h (j + 1) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) h2
  linarith

theorem Good.hunters_mono (hg : C.Good h) (j : ℕ) :
    (C.hunters h j : ℝ) ≤ C.hunters h (j + 1) := by
  cases j with
  | zero =>
    have := hg.two_le_hunters 0
    simp only [hunters, Nat.cast_one] at this ⊢
    linarith
  | succ j =>
    refine Nat.cast_le.2 (Nat.ceil_mono ?_)
    rw [div_le_div_iff₀ (hg.d_pos _) (hg.d_pos _)]
    have h1 := hg.d_succ_le (j + 1)
    have h2 := hg.d_pos (j + 1)
    have h3 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    rw [pow_succ 2 (j + 1)]
    nlinarith

/-- `δ` is small enough for the first `J + 1` intervals. -/
def Small (C : Rev V) (h : V → ℝ) (δ : ℝ) (J : ℕ) : Prop :=
  0 < δ ∧ ∀ j ≤ J, ∀ x, δ * (C.out x + C.hunters h j) ≤ 1

theorem Good.le_steps (hg : C.Good h) (hδ : 0 < δ) (j : ℕ) :
    29 / 10 * C.d h (j + 1) ≤ C.steps h δ (j + 1) * δ := by
  have h1 : 29 / 10 * C.d h (j + 1) / δ ≤ (C.steps h δ (j + 1) : ℝ) := Nat.le_ceil _
  rwa [div_le_iff₀ hδ] at h1

theorem Good.survival (hg : C.Good h) {J : ℕ} (hs : C.Small h δ J) (j : ℕ) (hj : j ≤ J) :
    (∀ x, 0 ≤ C.u h δ j x) ∧ (∀ x, 0 ≤ C.D h (C.hunters h j) (C.u h δ j) x) ∧
    (∀ x, C.u h δ j x ≤ 1 / 7300 * (63 / 20 * C.d h (j + 1) + C.EE h (j + 1) x)) ∧
    2 ^ j * C.E (C.u h δ j) ≤ 34 / 5 * (1 / 7300) * C.d h j ^ 2 := by
  obtain ⟨hδ, hsm⟩ := hs
  induction j with
  | zero =>
    have hs0 : ∀ x, δ * (C.out x + 1) ≤ 1 := by
      have := hsm 0 (Nat.zero_le _)
      simpa [hunters] using this
    have hn : (30 : ℝ) ≤ C.steps h δ 0 * δ := by
      have h1 : 30 / δ ≤ (C.steps h δ 0 : ℝ) := Nat.le_ceil _
      rwa [div_le_iff₀ hδ] at h1
    have h1 : ∀ x, C.u h δ 0 x ≤ 1 / 7300 := fun x => hg.first_interval hδ hs0 hn x
    have hd0 := hg.half_le_d_zero
    have hd1 := hg.d_le_succ 0
    refine ⟨fun x => hg.M_pow_nonneg hδ.le zero_le_one hs0 _ (fun _ => zero_le_one) x, fun x => ?_,
      fun x => ?_, ?_⟩
    · simp only [hunters, Nat.cast_one]
      change 0 ≤ C.D h 1 ((C.M h δ 1 ^ C.steps h δ 0) fun _ => 1) x
      rw [D_M_pow]
      refine hg.M_pow_nonneg hδ.le zero_le_one hs0 _ (fun y => ?_) x
      rw [D_apply, show C.L (fun _ => (1 : ℝ)) y = 0 by simp [L], zero_add, one_mul]
      exact div_nonneg zero_le_one (hg.pos y).le
    · have h2 := hg.EE_nonneg (0 + 1) x
      have h3 := h1 x
      linarith
    · have h2 := C.E_mono h1
      rw [C.E_const, show C.E (fun x => C.u h δ 0 x) = C.E (C.u h δ 0) from rfl] at h2
      rw [pow_zero, one_mul]
      nlinarith
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    have hs1 := hsm (j + 1) hj
    set b : ℝ := (C.hunters h (j + 1) : ℝ) with hb
    set n := C.steps h δ (j + 1) with hn
    set dj := C.d h (j + 1) with hdj
    have hb2 : 2 ≤ b := hg.two_le_hunters j
    have hb4 : 4 * 2 ^ (j + 1) ≤ b * dj := hg.le_hunters j
    have hd : 0 < dj := hg.d_pos _
    have hnd : 29 / 10 * dj ≤ n * δ := hg.le_steps hδ j
    have hu : C.u h δ (j + 1) = (C.M h δ b ^ n) (C.u h δ j) := rfl
    have hD : ∀ x, 0 ≤ C.D h b (C.u h δ j) x := by
      intro x
      have h1 := i2 x
      have h2 := hg.hunters_mono j
      have h3 : 0 ≤ C.u h δ j x / h x := div_nonneg (i1 x) (hg.pos x).le
      rw [D_apply] at h1 ⊢
      have := mul_le_mul_of_nonneg_right h2 h3
      linarith
    have k1 : ∀ x, 0 ≤ C.u h δ (j + 1) x := fun x => by
      rw [hu]
      exact hg.M_pow_nonneg hδ.le (by linarith) hs1 _ i1 x
    have k3 : ∀ x, C.u h δ (j + 1) x ≤ 1 / 7300 * (dj / 4 + C.EE h (j + 1) x) := fun x => by
      rw [hu]
      have h1 := hg.pointwise hδ.le hb2 hs1 (c := 1 / 7300) (a := dj / 4) (by norm_num)
        (by linarith) i3 n x
      have h2 : max (dj / 4) (63 / 20 * dj - n * δ) = dj / 4 := max_eq_left (by linarith)
      rwa [h2] at h1
    refine ⟨k1, fun x => ?_, fun x => ?_, ?_⟩
    · rw [hu, D_M_pow]
      exact hg.M_pow_nonneg hδ.le (by linarith) hs1 _ hD x
    · have h1 := k3 x
      have h2 := hg.EE_step (j + 1) x
      have h3 := hg.w_le_d (j + 1)
      have h4 := hg.d_le_succ (j + 1)
      linarith
    · have hloss := hg.mean_loss hδ.le (by linarith) hs1 hD n
      rw [← hu] at hloss
      have h0 := C.E_nonneg k1
      have hN : 58 / 5 * 2 ^ (j + 1) ≤ n * δ * b := by
        have h1 : 29 / 10 * dj * b ≤ n * δ * b :=
          mul_le_mul_of_nonneg_right hnd (by linarith)
        linarith
      have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      have hNpos : 0 < n * δ * b := by linarith
      have h1 := hg.mean_interval (j := j + 1) (g := C.u h δ (j + 1)) (c := 1 / 7300) (a := dj / 4)
        (S := C.E (C.u h δ j)) (N := n * δ * b) (f := C.u h δ j) (by norm_num) (by linarith) k1 hNpos
        k3 (by linarith) rfl
      refine h1.trans ?_
      have hS : 0 ≤ C.E (C.u h δ j) := C.E_nonneg i1
      have h2 : 2 ^ (j + 1) * (C.E (C.u h δ j) / (n * δ * b)) ≤ 5 / 58 * C.E (C.u h δ j) := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        have := mul_le_mul_of_nonneg_left hN hS
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hp.le
      have h4 : (2 : ℝ) ^ (j + 1) * (5 / 58 * C.E (C.u h δ j)) =
          5 / 29 * (2 ^ j * C.E (C.u h δ j)) := by
        rw [pow_succ]
        ring
      have h5 := hg.d_le_succ j
      have h6 : C.d h j ^ 2 ≤ 49 / 25 * dj ^ 2 := by
        have := pow_le_pow_left₀ (hg.d_pos j).le h5 2
        rw [mul_pow] at this
        linarith
      rw [h4] at h3
      have h7 : 0 ≤ dj ^ 2 := sq_nonneg _
      nlinarith

/-- **The mean number of survivors.** -/
theorem Good.survivors_le (hg : C.Good h) {J : ℕ} (hs : C.Small h δ J) :
    ∑ j ∈ range (J + 1), (C.hunters h (j + 1) : ℝ) * C.E (C.u h δ j) ≤ 12444 / 182500 := by
  have h1 : ∀ j ∈ range (J + 1), (C.hunters h (j + 1) : ℝ) * C.E (C.u h δ j) ≤
      2074 / 182500 * C.d h j := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨i1, -, -, i4⟩ := hg.survival hs j (by omega)
    have hS : 0 ≤ C.E (C.u h δ j) := C.E_nonneg i1
    have h2 := hg.hunters_le j
    have h3 := hg.d_pos (j + 1)
    have h4 := hg.d_pos j
    have h5 := hg.d_le_succ j
    have h6 := hg.d_le_one j
    have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h2 hS).trans ?_
    have h7 : C.E (C.u h δ j) ≤ 34 / 5 * (1 / 7300) * C.d h j ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp hS
      linarith
    have h8 : 4 * 2 ^ (j + 1) / C.d h (j + 1) * C.E (C.u h δ j) ≤
        34 / 5 * (1 / 7300) * (56 / 5) * C.d h j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h3, pow_succ]
      nlinarith
    rw [add_mul, one_mul]
    nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have := hg.sum_d_le (J + 1)
  linarith

/-- **The total time.** -/
theorem Good.time_le (hg : C.Good h) (hδ : 0 < δ) (J : ℕ) :
    δ * ∑ j ∈ range (J + 1), (C.steps h δ j : ℝ) ≤ 919 / 20 + (J + 1) * δ := by
  have h0 : δ * C.steps h δ 0 ≤ 30 + δ := by
    have h1 : (C.steps h δ 0 : ℝ) ≤ 30 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    have h3 : δ * (30 / δ + 1) = 30 + δ := by field_simp
    linarith
  have h1 : ∀ j, δ * C.steps h δ (j + 1) ≤ 29 / 10 * C.d h (j + 1) + δ := by
    intro j
    have h2 : (C.steps h δ (j + 1) : ℝ) ≤ 29 / 10 * C.d h (j + 1) / δ + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (by linarith [hg.d_pos (j + 1)]) hδ.le)).le
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    have h4 : δ * (29 / 10 * C.d h (j + 1) / δ + 1) = 29 / 10 * C.d h (j + 1) + δ := by field_simp
    linarith
  rw [sum_range_succ', mul_add]
  have h2 := sum_le_sum fun j (_ : j ∈ range J) => h1 j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 := hg.sum_d_le (J + 1)
  rw [sum_range_succ'] at h3
  have h4 := hg.half_le_d_zero
  linarith

end Rev

end Coal
