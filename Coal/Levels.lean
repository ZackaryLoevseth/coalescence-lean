module

public import Coal.Green

/-!
The levels `2 ^ j ≤ h x < 2 ^ (j + 1)` and the smoothed masses `d j`, which change by a factor of at
most `7 / 5` from one level to the next and have total at most `6`.
-/

@[expose] public section

open Finset

namespace Coal

/-- The weight `(5 / 7) ^ |i - j|`. -/
noncomputable def wt (i j : ℕ) : ℝ := (5 / 7) ^ ((i - j) + (j - i))

theorem wt_pos (i j : ℕ) : 0 < wt i j := by unfold wt; positivity

theorem wt_le_one (i j : ℕ) : wt i j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem wt_self (i : ℕ) : wt i i = 1 := by simp [wt]

theorem wt_add (i j : ℕ) : wt (i + j) i = (5 / 7) ^ j := by
  unfold wt
  congr 1
  omega

theorem wt_succ_le (i j : ℕ) : wt i (j + 1) ≤ 7 / 5 * wt i j := by
  unfold wt
  rcases Nat.lt_or_ge j i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + k + 1 - (j + 1) + (j + 1 - (j + k + 1)) = k by omega,
      show j + k + 1 - j + (j - (j + k + 1)) = k + 1 by omega, pow_succ]
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i - (i + k + 1) + (i + k + 1 - i) = k + 1 by omega,
      show i - (i + k) + (i + k - i) = k by omega, pow_succ]
    have : (0 : ℝ) < (5 / 7) ^ k := by positivity
    linarith

theorem le_wt_succ (i j : ℕ) : wt i j ≤ 7 / 5 * wt i (j + 1) := by
  unfold wt
  rcases Nat.lt_or_ge j i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + k + 1 - (j + 1) + (j + 1 - (j + k + 1)) = k by omega,
      show j + k + 1 - j + (j - (j + k + 1)) = k + 1 by omega, pow_succ]
    have : (0 : ℝ) < (5 / 7) ^ k := by positivity
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i - (i + k + 1) + (i + k + 1 - i) = k + 1 by omega,
      show i - (i + k) + (i + k - i) = k by omega, pow_succ]
    linarith

theorem geom_le (n : ℕ) : ∑ k ∈ range n, ((5 : ℝ) / 7) ^ k ≤ 7 / 2 := by
  have h := geom_sum_eq (x := (5 : ℝ) / 7) (by norm_num) n
  rw [h]
  have : (0 : ℝ) ≤ (5 / 7) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

theorem sum_wt_le (i n : ℕ) : ∑ j ∈ range n, wt i j ≤ 6 := by
  have h1 : ∑ j ∈ range n, wt i j ≤ ∑ j ∈ range (i + 1 + n), wt i j :=
    sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      rw [mem_range] at hj ⊢
      omega) fun j _ _ => (wt_pos i j).le
  refine h1.trans ?_
  rw [sum_range_add, ← sum_range_reflect]
  have h2 : ∑ j ∈ range (i + 1), wt i (i + 1 - 1 - j) = ∑ j ∈ range (i + 1), ((5 : ℝ) / 7) ^ j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    unfold wt
    congr 1
    omega
  have h3 : ∑ j ∈ range n, wt i (i + 1 + j) = 5 / 7 * ∑ j ∈ range n, ((5 : ℝ) / 7) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold wt
    rw [← pow_succ']
    congr 1
    omega
  rw [h2, h3]
  have h4 := geom_le (i + 1)
  have h5 := geom_le n
  linarith

/-- The level of a number `t ≥ 1`: the `j` with `2 ^ j ≤ t < 2 ^ (j + 1)`. -/
noncomputable def lev (t : ℝ) : ℕ := Nat.log 2 ⌊t⌋₊

theorem le_lev {t : ℝ} (ht : 1 ≤ t) (j : ℕ) : j ≤ lev t ↔ 2 ^ j ≤ t := by
  have h1 : ⌊t⌋₊ ≠ 0 := by
    rw [Ne, Nat.floor_eq_zero]
    linarith
  unfold lev
  rw [Nat.le_log_iff_pow_le (by norm_num) h1, Nat.le_floor_iff (by linarith)]
  push_cast
  rfl

theorem pow_lev_le {t : ℝ} (ht : 1 ≤ t) : 2 ^ lev t ≤ t := (le_lev ht _).1 le_rfl

theorem lt_pow_lev {t : ℝ} (ht : 1 ≤ t) : t < 2 ^ (lev t + 1) := by
  by_contra h
  have := (le_lev ht (lev t + 1)).2 (not_lt.1 h)
  omega

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V) (h : V → ℝ)

/-- The smoothed mass of level `j`. -/
noncomputable def d (j : ℕ) : ℝ := 1 / 2 * C.E fun x => h x * wt (lev (h x)) j

/-- The mass of level `j`. -/
noncomputable def w (j : ℕ) : ℝ := 1 / 2 * C.E fun x => if lev (h x) = j then h x else 0

variable {C h}

theorem Good.d_pos (hg : C.Good h) (j : ℕ) : 0 < C.d h j := by
  have h1 : 0 < C.E fun x => h x * wt (lev (h x)) j := by
    refine sum_pos (fun x _ => mul_pos (C.pi_pos x) (mul_pos (hg.pos x) (wt_pos _ _))) ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := C.pi_sum
    rw [hne, sum_empty] at this
    norm_num at this
  unfold d
  linarith

theorem Good.d_le_one (hg : C.Good h) (j : ℕ) : C.d h j ≤ 1 := by
  have h1 : (C.E fun x => h x * wt (lev (h x)) j) ≤ C.E h :=
    C.E_mono fun x => mul_le_of_le_one_right (hg.pos x).le (wt_le_one _ _)
  rw [hg.mean] at h1
  unfold d
  linarith

theorem Good.d_succ_le (hg : C.Good h) (j : ℕ) : C.d h (j + 1) ≤ 7 / 5 * C.d h j := by
  have h1 : (C.E fun x => h x * wt (lev (h x)) (j + 1)) ≤
      C.E fun x => 7 / 5 * (h x * wt (lev (h x)) j) := C.E_mono fun x => by
    have := mul_le_mul_of_nonneg_left (wt_succ_le (lev (h x)) j) (hg.pos x).le
    linarith
  rw [C.E_smul] at h1
  unfold d
  linarith

theorem Good.d_le_succ (hg : C.Good h) (j : ℕ) : C.d h j ≤ 7 / 5 * C.d h (j + 1) := by
  have h1 : (C.E fun x => h x * wt (lev (h x)) j) ≤
      C.E fun x => 7 / 5 * (h x * wt (lev (h x)) (j + 1)) := C.E_mono fun x => by
    have := mul_le_mul_of_nonneg_left (le_wt_succ (lev (h x)) j) (hg.pos x).le
    linarith
  rw [C.E_smul] at h1
  unfold d
  linarith

theorem Good.half_le_d_zero (hg : C.Good h) : 1 / 2 ≤ C.d h 0 := by
  have h1 : C.E (fun _ => 1) ≤ C.E fun x => h x * wt (lev (h x)) 0 := C.E_mono fun x => by
    have h2 := pow_lev_le (hg.one_le x)
    have h3 : wt (lev (h x)) 0 = (5 / 7) ^ lev (h x) := by simp [wt]
    rw [h3]
    calc (1 : ℝ) ≤ (10 / 7) ^ lev (h x) := one_le_pow₀ (by norm_num)
      _ = 2 ^ lev (h x) * (5 / 7) ^ lev (h x) := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [C.E_const] at h1
  unfold d
  linarith

theorem Good.sum_d_le (hg : C.Good h) (n : ℕ) : ∑ j ∈ range n, C.d h j ≤ 6 := by
  have h1 : ∑ j ∈ range n, C.d h j = 1 / 2 * C.E fun x => h x * ∑ j ∈ range n, wt (lev (h x)) j := by
    unfold d E
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
  have h2 : (C.E fun x => h x * ∑ j ∈ range n, wt (lev (h x)) j) ≤ C.E fun x => 6 * h x :=
    C.E_mono fun x => by
      have := mul_le_mul_of_nonneg_left (sum_wt_le (lev (h x)) n) (hg.pos x).le
      linarith
  rw [C.E_smul, hg.mean] at h2
  rw [h1]
  linarith

theorem Good.w_le_d (hg : C.Good h) (j : ℕ) : C.w h j ≤ C.d h j := by
  have h1 : (C.E fun x => if lev (h x) = j then h x else 0) ≤ C.E fun x => h x * wt (lev (h x)) j :=
    C.E_mono fun x => by
      split_ifs with hx
      · rw [hx, wt_self, mul_one]
      · exact mul_nonneg (hg.pos x).le (wt_pos _ _).le
  unfold d w
  linarith

theorem Good.w_nonneg (hg : C.Good h) (j : ℕ) : 0 ≤ C.w h j := by
  have : 0 ≤ C.E fun x => if lev (h x) = j then h x else 0 := C.E_nonneg fun x => by
    split_ifs
    · exact (hg.pos x).le
    · exact le_rfl
  unfold w
  linarith

/-- The points at level `j` or higher have mass at most `2 * d j / 2 ^ j`. -/
theorem Good.mass_le (hg : C.Good h) (j : ℕ) :
    2 ^ j * C.E (fun x => if 2 ^ j ≤ h x then 1 else 0) ≤ 2 * C.d h j := by
  rw [← C.E_smul]
  have h1 : (C.E fun x => 2 ^ j * (if 2 ^ j ≤ h x then (1 : ℝ) else 0)) ≤
      C.E fun x => h x * wt (lev (h x)) j := C.E_mono fun x => by
    split_ifs with hx
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((le_lev (hg.one_le x) j).2 hx)
      have h2 := pow_lev_le (hg.one_le x)
      rw [hk] at h2 ⊢
      rw [wt_add, mul_one]
      calc (2 : ℝ) ^ j ≤ 2 ^ j * (10 / 7) ^ k :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        _ = 2 ^ (j + k) * (5 / 7) ^ k := by
          rw [pow_add, mul_assoc, ← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    · rw [mul_zero]
      exact mul_nonneg (hg.pos x).le (wt_pos _ _).le
  unfold d
  linarith

theorem pair_aux {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) {j : ℕ} (h1 : j ≤ lev s) (h2 : lev s ≤ lev t) :
    2 ^ j * s ≤ s * wt (lev s) j * (t * wt (lev t) j) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h2
  have h3 := pow_lev_le ht
  rw [hl, hk, add_assoc] at h3 ⊢
  rw [wt_add, wt_add]
  have h4 : (2 : ℝ) ^ j ≤ (5 / 7) ^ k * (2 ^ (j + (k + l)) * (5 / 7) ^ (k + l)) := by
    have e : ((5 : ℝ) / 7) ^ k * (2 ^ (j + (k + l)) * (5 / 7) ^ (k + l)) =
        2 ^ j * ((50 / 49) ^ k * (10 / 7) ^ l) := by
      rw [show (50 : ℝ) / 49 = 5 / 7 * 2 * (5 / 7) by norm_num,
        show (10 : ℝ) / 7 = 2 * (5 / 7) by norm_num]
      simp only [mul_pow, pow_add]
      ring
    rw [e]
    refine le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
      exact one_le_pow₀ (by norm_num)
  have h5 : (5 / 7 : ℝ) ^ k * (2 ^ (j + (k + l)) * (5 / 7) ^ (k + l)) ≤
      (5 / 7) ^ k * (t * (5 / 7) ^ (k + l)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
  calc 2 ^ j * s = s * 2 ^ j := mul_comm _ _
    _ ≤ s * ((5 / 7) ^ k * (t * (5 / 7) ^ (k + l))) :=
      mul_le_mul_of_nonneg_left (h4.trans h5) (by linarith)
    _ = _ := by ring

/-- Pairs of points at level `j` or higher. -/
theorem Good.pairs_le (hg : C.Good h) (j : ℕ) :
    2 ^ j * C.E (fun x => C.E fun y => if 2 ^ j ≤ h x ∧ 2 ^ j ≤ h y then min (h x) (h y) else 0) ≤
      4 * C.d h j ^ 2 := by
  have h1 : (C.E fun x => 2 ^ j *
      C.E fun y => if 2 ^ j ≤ h x ∧ 2 ^ j ≤ h y then min (h x) (h y) else 0) ≤
      C.E fun x => (C.E fun y => h y * wt (lev (h y)) j) * (h x * wt (lev (h x)) j) := by
    refine C.E_mono fun x => ?_
    rw [← C.E_smul, mul_comm (C.E _), ← C.E_smul]
    refine C.E_mono fun y => ?_
    split_ifs with hxy
    · have hx := (le_lev (hg.one_le x) j).2 hxy.1
      have hy := (le_lev (hg.one_le y) j).2 hxy.2
      rcases le_total (lev (h x)) (lev (h y)) with hl | hl
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
          (pair_aux (hg.one_le x) (hg.one_le y) hx hl)
      · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
          ((pair_aux (hg.one_le y) (hg.one_le x) hy hl).trans (le_of_eq (by ring)))
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg (hg.pos x).le (wt_pos _ _).le)
        (mul_nonneg (hg.pos y).le (wt_pos _ _).le)
  rw [C.E_smul, C.E_smul] at h1
  refine h1.trans (le_of_eq ?_)
  unfold d
  ring

end Rev

end Coal
