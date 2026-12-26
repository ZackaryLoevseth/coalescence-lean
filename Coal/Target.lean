module

public import Coal.Product

/-!
A moving target.  Walker `k` is killed when it is at the same place as one of the walkers in `H`.
As a function of the place of walker `k`, the root mean square (over the other walkers) of the
survival probability satisfies the same inequality as if it were killed at rate `|H| / h`.
-/

@[expose] public section

open Finset Function

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One step of length `δ` for all walkers together. -/
noncomputable def P (δ : ℝ) (F : (I → V) → ℝ) (x : I → V) : ℝ := F x - δ * ∑ i, C.LI i F x

/-- The root mean square of `F` as a function of the place `z` of walker `k`. -/
noncomputable def rms (k : I) (F : (I → V) → ℝ) (z : V) : ℝ :=
  Real.sqrt (C.EI fun x => F (update x k z) ^ 2)

/-- Set `F` to `0` where walker `k` is at the same place as a walker in `H`. -/
noncomputable def kill (H : Finset I) (k : I) (F : (I → V) → ℝ) (x : I → V) : ℝ :=
  if ∃ i ∈ H, x i = x k then 0 else F x

/-- The part of one step, seen from walker `k` at `z`, that leaves walker `k` at `z`. -/
noncomputable def Q (δ : ℝ) (k : I) (z : V) (f g : (I → V) → ℝ) : ℝ :=
  (1 - δ * C.out z) * C.EI (fun x => f x * g x) -
    δ * ∑ i ∈ univ.erase k, C.EI (fun x => f x * C.LI i g x)

variable {C} {δ : ℝ} {k : I} {z : V}

theorem out_nonneg (x : V) : 0 ≤ C.out x := sum_nonneg fun y _ => C.q_nonneg x y

theorem Q_self_nonneg (hδ : 0 ≤ δ) {O : ℝ} (hO : ∀ x, C.out x ≤ O)
    (hs : δ * (O * (1 + 2 * Fintype.card I)) ≤ 1) (f : (I → V) → ℝ) : 0 ≤ C.Q δ k z f f := by
  have h1 : ∑ i ∈ univ.erase k, C.EI (fun x => f x * C.LI i f x) ≤
      ∑ i ∈ univ.erase k, 2 * O * C.EI (fun x => f x ^ 2) := sum_le_sum fun i _ => C.LI_le hO i f
  have hO0 : 0 ≤ O := (out_nonneg z).trans (hO z)
  have h2 : 0 ≤ C.EI (fun x => f x ^ 2) := C.EI_nonneg fun x => sq_nonneg _
  have h3 : ∑ i ∈ univ.erase k, 2 * O * C.EI (fun x => f x ^ 2) ≤
      Fintype.card I * (2 * O * C.EI (fun x => f x ^ 2)) := by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_univ _
  have h4 : C.EI (fun x => f x * f x) = C.EI (fun x => f x ^ 2) := by
    congr 1
    funext x
    ring
  unfold Q
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h3) hδ
  have h6 := mul_le_mul_of_nonneg_left (hO z) hδ
  have h7 := mul_le_mul_of_nonneg_right hs h2
  have h8 := mul_le_mul_of_nonneg_right h6 h2
  linarith

theorem Q_expand (t : ℝ) (f g : (I → V) → ℝ) :
    C.Q δ k z (fun x => f x + t * g x) (fun x => f x + t * g x) =
      C.Q δ k z g g * (t * t) + 2 * C.Q δ k z f g * t + C.Q δ k z f f := by
  have e1 : C.EI (fun x => (f x + t * g x) * (f x + t * g x)) = C.EI (fun x => f x * f x) +
      2 * t * C.EI (fun x => f x * g x) + t * t * C.EI (fun x => g x * g x) := by
    rw [← C.EI_smul, ← C.EI_smul, ← C.EI_add, ← C.EI_add]
    congr 1
    funext x
    ring
  have e2 : ∀ i, C.EI (fun x => (f x + t * g x) * C.LI i (fun x => f x + t * g x) x) =
      C.EI (fun x => f x * C.LI i f x) + 2 * t * C.EI (fun x => f x * C.LI i g x) +
        t * t * C.EI (fun x => g x * C.LI i g x) := by
    intro i
    have h1 : 2 * t * C.EI (fun x => f x * C.LI i g x) =
        t * C.EI (fun x => f x * C.LI i g x) + t * C.EI (fun x => g x * C.LI i f x) := by
      rw [C.LI_symm i g f]
      ring
    rw [h1, ← C.EI_smul, ← C.EI_smul, ← C.EI_smul, ← C.EI_add, ← C.EI_add, ← C.EI_add]
    congr 1
    funext x
    rw [C.LI_add, C.LI_smul]
    ring
  unfold Q
  simp only [e1, e2, sum_add_distrib, ← mul_sum]
  ring

theorem Q_sq_le (hδ : 0 ≤ δ) {O : ℝ} (hO : ∀ x, C.out x ≤ O)
    (hs : δ * (O * (1 + 2 * Fintype.card I)) ≤ 1) (f g : (I → V) → ℝ) :
    C.Q δ k z f g ^ 2 ≤ C.Q δ k z f f * C.Q δ k z g g := by
  have h := discrim_le_zero (a := C.Q δ k z g g) (b := 2 * C.Q δ k z f g) (c := C.Q δ k z f f)
    fun t => by
      rw [← Q_expand]
      exact Q_self_nonneg hδ hO hs _
  unfold discrim at h
  nlinarith

variable {h : V → ℝ}

theorem Good.Q_self_le (hg : C.Good h) (hδ : 0 ≤ δ) {H : Finset I} (hk : k ∉ H)
    {f : (I → V) → ℝ} (hf : ∀ x, ∀ i ∈ H, x i = z → f x = 0) :
    C.Q δ k z f f ≤ (1 - δ * (C.out z + H.card / h z)) * C.EI (fun x => f x ^ 2) := by
  have h1 : ∑ i ∈ H, C.EI (fun x => f x * C.LI i f x) ≤
      ∑ i ∈ univ.erase k, C.EI (fun x => f x * C.LI i f x) :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_erase.2 ⟨fun e => hk (e ▸ hi), mem_univ _⟩) fun i _ _ => C.LI_nonneg i f
  have h2 : ∑ _i ∈ H, C.EI (fun x => f x ^ 2) / h z ≤ ∑ i ∈ H, C.EI (fun x => f x * C.LI i f x) :=
    sum_le_sum fun i hi => by
      rw [div_le_iff₀ (hg.pos z), mul_comm]
      exact hg.LI_vanish i z fun x hx => hf x i hi hx
  rw [sum_const, nsmul_eq_mul] at h2
  have h4 : C.EI (fun x => f x * f x) = C.EI (fun x => f x ^ 2) := by
    congr 1
    funext x
    ring
  unfold Q
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h1) hδ
  have h6 : (1 - δ * (C.out z + H.card / h z)) * C.EI (fun x => f x ^ 2) =
      (1 - δ * C.out z) * C.EI (fun x => f x ^ 2) -
        δ * (H.card * (C.EI (fun x => f x ^ 2) / h z)) := by ring
  rw [h6]
  linarith

/-- One step seen from walker `k` at `z`. -/
theorem P_update (δ : ℝ) (k : I) (z : V) (F : (I → V) → ℝ) (x : I → V) :
    C.P δ F (update x k z) = (1 - δ * C.out z) * F (update x k z) -
      δ * ∑ i ∈ univ.erase k, C.LI i (fun x => F (update x k z)) x +
      δ * ∑ y, C.q z y * F (update x k y) := by
  have h1 : ∀ i ∈ univ.erase k, C.LI i F (update x k z) = C.LI i (fun x => F (update x k z)) x := by
    intro i hi
    have hik : i ≠ k := ne_of_mem_erase hi
    unfold LI
    rw [update_of_ne hik]
    refine sum_congr rfl fun y _ => ?_
    rw [update_comm hik.symm]
  have h2 : C.LI k F (update x k z) =
      C.out z * F (update x k z) - ∑ y, C.q z y * F (update x k y) := by
    rw [C.LI_update]
    unfold L out
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  unfold P
  rw [← add_sum_erase univ _ (mem_univ k), sum_congr rfl h1, h2]
  ring

theorem rms_nonneg (k : I) (F : (I → V) → ℝ) (z : V) : 0 ≤ C.rms k F z := Real.sqrt_nonneg _

theorem rms_sq (k : I) (F : (I → V) → ℝ) (z : V) :
    C.rms k F z ^ 2 = C.EI fun x => F (update x k z) ^ 2 :=
  Real.sq_sqrt (C.EI_nonneg fun _ => sq_nonneg _)

/-- Cauchy-Schwarz with the walker `k` held at two places. -/
theorem EI_mul_le_rms (k : I) (F G : (I → V) → ℝ) (z y : V) :
    C.EI (fun x => G (update x k z) * F (update x k y)) ≤ C.rms k G z * C.rms k F y := by
  have h1 := C.EI_mul_sq_le (fun x => G (update x k z)) fun x => F (update x k y)
  rw [← rms_sq, ← rms_sq, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg (rms_nonneg _ _ _) (rms_nonneg _ _ _))

/-- **Moving target.** -/
theorem Good.target (hg : C.Good h) (hδ : 0 ≤ δ) {O : ℝ} (hO : ∀ x, C.out x ≤ O)
    (hs : δ * (O * (1 + 2 * Fintype.card I)) ≤ 1) {H : Finset I} (hk : k ∉ H)
    (hs' : ∀ x, δ * (C.out x + H.card) ≤ 1) {F : (I → V) → ℝ}
    (hF : ∀ x, (∃ i ∈ H, x i = x k) → F x = 0) (z : V) :
    C.rms k (kill H k (C.P δ F)) z ≤ C.M h δ H.card (C.rms k F) z := by
  set G := kill H k (C.P δ F) with hG
  set c := 1 - δ * (C.out z + H.card / h z) with hc
  have hc0 : 0 ≤ c := by
    have h1 : (H.card : ℝ) / h z ≤ H.card := div_le_self (Nat.cast_nonneg _) (hg.one_le z)
    have h2 := mul_le_mul_of_nonneg_left h1 hδ
    have h3 := hs' z
    linarith
  have hup : ∀ x : I → V, ∀ i ∈ H, x i = z → ∃ i ∈ H, update x k z i = update x k z k := by
    intro x i hi hx
    refine ⟨i, hi, ?_⟩
    rw [update_self, update_of_ne (fun e : i = k => hk (e ▸ hi)), hx]
  have hGz : ∀ x : I → V, ∀ i ∈ H, x i = z → G (update x k z) = 0 := fun x i hi hx =>
    ite_eq_left (hup x i hi hx)
  have hFz : ∀ x : I → V, ∀ i ∈ H, x i = z → F (update x k z) = 0 := fun x i hi hx =>
    hF _ (hup x i hi hx)
  have hQ : C.Q δ k z (fun x => G (update x k z)) (fun x => F (update x k z)) ≤
      c * (C.rms k G z * C.rms k F z) := by
    have h1 := Q_sq_le (k := k) (z := z) hδ hO hs (fun x => G (update x k z))
      fun x => F (update x k z)
    have h2 := hg.Q_self_le hδ hk hGz
    have h3 := hg.Q_self_le hδ hk hFz
    rw [← hc, ← rms_sq] at h2 h3
    have h4 := Q_self_nonneg (k := k) (z := z) hδ hO hs fun x => F (update x k z)
    have h5 : C.Q δ k z (fun x => G (update x k z)) (fun x => F (update x k z)) ^ 2 ≤
        (c * (C.rms k G z * C.rms k F z)) ^ 2 := by
      refine h1.trans ((mul_le_mul h2 h3 h4 (mul_nonneg hc0 (sq_nonneg _))).trans (le_of_eq ?_))
      ring
    exact le_of_sq_le_sq h5 (mul_nonneg hc0 (mul_nonneg (rms_nonneg _ _ _) (rms_nonneg _ _ _)))
  have hsq : C.rms k G z ^ 2 = C.Q δ k z (fun x => G (update x k z)) (fun x => F (update x k z)) +
      δ * ∑ y, C.q z y * C.EI (fun x => G (update x k z) * F (update x k y)) := by
    have h1 : ∀ x : I → V, G (update x k z) ^ 2 = G (update x k z) * C.P δ F (update x k z) := by
      intro x
      rw [hG]
      unfold kill
      split_ifs <;> ring
    rw [rms_sq]
    simp only [h1, P_update]
    unfold Q
    simp only [← C.EI_smul, ← C.EI_sum, ← C.EI_sub, ← C.EI_add]
    congr 1
    funext x
    simp only [mul_sum]
    rw [mul_add, mul_sub, mul_sum, mul_sum]
    congr 1
    · congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hsum : ∑ y, C.q z y * C.EI (fun x => G (update x k z) * F (update x k y)) ≤
      C.rms k G z * ∑ y, C.q z y * C.rms k F y := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (EI_mul_le_rms (C := C) k F G z y) (C.q_nonneg z y)
    linarith
  have hsum' := mul_le_mul_of_nonneg_left hsum hδ
  have hR : C.M h δ H.card (C.rms k F) z = c * C.rms k F z + δ * ∑ y, C.q z y * C.rms k F y := by
    rw [M_eq]
  have hR0 : 0 ≤ C.M h δ H.card (C.rms k F) z := by
    rw [hR]
    exact add_nonneg (mul_nonneg hc0 (rms_nonneg _ _ _)) (mul_nonneg hδ
      (sum_nonneg fun y _ => mul_nonneg (C.q_nonneg z y) (rms_nonneg _ _ _)))
  rcases (rms_nonneg (C := C) k G z).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hR0
  · refine le_of_mul_le_mul_left ?_ h0
    rw [hR]
    nlinarith

/-! ### Iteration -/

/-- `n` steps in which walker `k` is killed whenever it meets a walker in `H`, at the start too. -/
noncomputable def hunt (C : Rev V) (δ : ℝ) (H : Finset I) (k : I) (F : (I → V) → ℝ) :
    ℕ → (I → V) → ℝ
  | 0 => kill H k F
  | n + 1 => kill H k (C.P δ (hunt C δ H k F n))

theorem hunt_eq_zero (H : Finset I) (k : I) (F : (I → V) → ℝ) (n : ℕ) (x : I → V)
    (hx : ∃ i ∈ H, x i = x k) : C.hunt δ H k F n x = 0 := by
  cases n <;> exact ite_eq_left hx

theorem rms_kill_le (H : Finset I) (k : I) (F : (I → V) → ℝ) (z : V) :
    C.rms k (kill H k F) z ≤ C.rms k F z := by
  refine Real.sqrt_le_sqrt (C.EI_mono fun x => ?_)
  unfold kill
  split_ifs
  · nlinarith [sq_nonneg (F (update x k z))]
  · exact le_rfl

theorem Good.rms_hunt_le (hg : C.Good h) (hδ : 0 ≤ δ) {O : ℝ} (hO : ∀ x, C.out x ≤ O)
    (hs : δ * (O * (1 + 2 * Fintype.card I)) ≤ 1) {H : Finset I} (hk : k ∉ H)
    (hs' : ∀ x, δ * (C.out x + H.card) ≤ 1) (F : (I → V) → ℝ) {g : V → ℝ}
    (hF : ∀ z, C.rms k F z ≤ g z) (n : ℕ) (z : V) :
    C.rms k (C.hunt δ H k F n) z ≤ (C.M h δ H.card ^ n) g z := by
  induction n generalizing z with
  | zero => exact (rms_kill_le H k F z).trans (hF z)
  | succ n ih =>
    refine (hg.target hδ hO hs hk hs' (fun x hx => hunt_eq_zero H k F n x hx) z).trans ?_
    rw [pow_succ']
    exact hg.M_mono hδ (Nat.cast_nonneg _) hs' ih z

theorem EI_le_rms (k : I) (F : (I → V) → ℝ) : C.EI F ≤ C.E (C.rms k F) := by
  rw [C.EI_resample k]
  have h1 : (C.EI fun x => C.E fun y => F (update x k y)) =
      C.E fun y => C.EI fun x => F (update x k y) := by
    unfold E
    rw [C.EI_sum]
    exact sum_congr rfl fun y _ => C.EI_smul _ _
  rw [h1]
  refine C.E_mono fun z => ?_
  have h2 := C.EI_mul_sq_le (fun x => F (update x k z)) fun _ => 1
  simp only [mul_one, one_pow, C.EI_const] at h2
  rw [← rms_sq] at h2
  exact le_of_sq_le_sq h2 (rms_nonneg _ _ _)

theorem EI_P (δ : ℝ) (F : (I → V) → ℝ) : C.EI (C.P δ F) = C.EI F := by
  have h1 : C.EI (C.P δ F) = C.EI fun x => F x - δ * ∑ i, C.LI i F x := rfl
  rw [h1, C.EI_sub, C.EI_smul, C.EI_sum]
  simp only [C.EI_LI, sum_const_zero, mul_zero, sub_zero]

/-- With no hunters nothing is lost. -/
theorem EI_hunt_empty (δ : ℝ) (k : I) (F : (I → V) → ℝ) (n : ℕ) :
    C.EI (C.hunt δ ∅ k F n) = C.EI F := by
  have h0 : ∀ G : (I → V) → ℝ, kill ∅ k G = G := fun G => by
    funext x
    simp [kill]
  induction n with
  | zero =>
    change C.EI (kill ∅ k F) = _
    rw [h0]
  | succ n ih =>
    change C.EI (kill ∅ k (C.P δ (C.hunt δ ∅ k F n))) = _
    rw [h0, EI_P, ih]

end Rev

end Coal
