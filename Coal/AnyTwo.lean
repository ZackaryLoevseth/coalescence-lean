module

public import Coal.FirstMeeting

/-!
**Two independent walks from any two places meet within `3 / 2` of Kemeny's constant**, in the mean.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Rev

variable {C : Rev V} {m M : V → V → ℝ}

/-- For every place `x` a ladder of laws `μ 0 x, …, μ N x` from the reversible law up to the walk
that stands at `x`.  A walk with the law `μ (k + 1) x` goes over to `μ k x` at rate `r k`. -/
structure Ladder (C : Rev V) (N : ℕ) (r : ℕ → ℝ) (μ : ℕ → V → V → ℝ) : Prop where
  pos : ∀ k < N, 0 < r k
  nonneg : ∀ k ≤ N, ∀ x u, 0 ≤ μ k x u
  sum : ∀ k ≤ N, ∀ x, ∑ u, μ k x u = 1
  bot : ∀ x u, μ 0 x u = C.pi u
  top : ∀ x u, μ N x u = if u = x then 1 else 0
  step : ∀ k < N, ∀ x f, ∑ u, μ (k + 1) x u * C.L f u =
    r k * (∑ u, μ (k + 1) x u * f u - ∑ u, μ k x u * f u)

variable {N : ℕ} {r : ℕ → ℝ} {μ : ℕ → V → V → ℝ}

/-- The function `γ` that belongs to the law `μ k x`. -/
noncomputable def level (C : Rev V) (m : V → V → ℝ) (μ : ℕ → V → V → ℝ) (k : ℕ) (x z : V) : ℝ :=
  ∑ u, μ k x u * C.green m u z

theorem Ladder.L_level (hl : C.Ladder N r μ) (hm : C.IsHit m) {k : ℕ} (hk : k ≤ N) (x z : V) :
    C.L (C.level m μ k x) z = μ k x z / C.pi z - 1 := by
  have h1 : C.L (C.level m μ k x) z = ∑ u, μ k x u * C.L (fun a => C.green m a u) z := by
    unfold L level
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [hm.green_symm u z, hm.green_symm u a]
    ring
  rw [h1]
  simp only [hm.L_green, mul_sub, mul_one, sum_sub_distrib, hl.sum k hk x]
  rw [sum_eq_single z]
  · simp only [ite_true]
    ring
  · intro u _ hu
    rw [ite_eq_right (Ne.symm hu), zero_div, mul_zero]
  · exact fun h => absurd (mem_univ z) h

theorem E_level (hm : C.IsHit m) (k : ℕ) (x : V) : C.E (C.level m μ k x) = 0 := by
  have h1 : C.E (C.level m μ k x) = ∑ u, μ k x u * C.E fun z => C.green m z u := by
    unfold E level
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
    rw [hm.green_symm u z]
    ring
  rw [h1]
  simp only [E_green, mul_zero, sum_const_zero]

/-- The function `γ` of a level is at least minus the mean time to the lowest level. -/
theorem Ladder.neg_le_level (hl : C.Ladder N r μ) (hm : C.IsHit m) {k : ℕ} (hk : k ≤ N) (x z : V) :
    -∑ j ∈ range k, 1 / r j ≤ C.level m μ k x z := by
  induction k with
  | zero =>
    have h1 : C.level m μ 0 x z = 0 := by
      unfold level
      simp only [hl.bot]
      exact C.E_green m z
    simp [h1]
  | succ k ih =>
    have h1 := hl.step k hk x fun a => C.green m a z
    have h2 : ∑ u, μ (k + 1) x u * C.L (fun a => C.green m a z) u = μ (k + 1) x z / C.pi z - 1 := by
      simp only [hm.L_green, mul_sub, mul_one, sum_sub_distrib, hl.sum (k + 1) hk x]
      rw [sum_eq_single z]
      · simp only [ite_true]
        ring
      · intro u _ hu
        rw [ite_eq_right hu, zero_div, mul_zero]
      · exact fun h => absurd (mem_univ z) h
    rw [h2] at h1
    change _ = r k * (C.level m μ (k + 1) x z - C.level m μ k x z) at h1
    have h3 := hl.pos k hk
    have h4 : 0 ≤ μ (k + 1) x z / C.pi z := div_nonneg (hl.nonneg _ hk x z) (C.pi_pos z).le
    have h5 : -(1 / r k) ≤ C.level m μ (k + 1) x z - C.level m μ k x z := by
      rw [← neg_div, div_le_iff₀ h3]
      linarith
    have h6 := ih (by omega)
    rw [sum_range_succ]
    linarith

/-- The mean meeting time of a walk with the law `μ k x` and a walk with the law `μ l y`. -/
noncomputable def meetAt (M : V → V → ℝ) (μ : ℕ → V → V → ℝ) (x y : V) (k l : ℕ) : ℝ :=
  ∑ u, μ k x u * ∑ v, μ l y v * M u v

/-- **Two walks on their ladders** meet, in the mean, within half of the sum of Kemeny's constant
and the mean times they need to get down. -/
theorem Ladder.meetAt_le (hl : C.Ladder N r μ) (hM : C.IsMeet M) (hm : C.IsHit m) (x y : V) :
    ∀ n k l, k + l = n → k ≤ N → l ≤ N → meetAt M μ x y k l ≤
      (∑ j ∈ range k, 1 / r j + ∑ j ∈ range l, 1 / r j + C.kemeny m) / 2 := by
  have h0 : ∀ k ≤ N, ∀ x, ∑ u, μ k x u * C.oneSided M u ≤
      (C.kemeny m + ∑ j ∈ range k, 1 / r j) / 2 := fun k hk x =>
    hM.sum_oneSided_le' hm (hl.nonneg k hk x) (hl.sum k hk x) (hl.L_level hm hk x)
      (E_level hm k x) (hl.neg_le_level hm hk x)
  have hswap : ∀ k l, meetAt M μ x y k l = ∑ v, μ l y v * ∑ u, μ k x u * M u v := by
    intro k l
    unfold meetAt
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  intro n
  induction n with
  | zero =>
    intro k l hkl hk hl'
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    have h1 := h0 0 hk x
    have h2 : meetAt M μ x y 0 0 = ∑ u, μ 0 x u * C.oneSided M u := by
      unfold meetAt oneSided E
      simp only [hl.bot]
    rw [h2]
    simp only [range_zero, sum_empty] at h1 ⊢
    linarith
  | succ n ih =>
    intro k l hkl hk hl'
    rcases Nat.eq_zero_or_pos l with rfl | hlp
    · have h1 := h0 k hk x
      have h2 : meetAt M μ x y k 0 = ∑ u, μ k x u * C.oneSided M u := by
        unfold meetAt oneSided E
        simp only [hl.bot]
      rw [h2]
      simp only [range_zero, sum_empty] at h1 ⊢
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have h1 := h0 l hl' y
      have h2 : meetAt M μ x y 0 l = ∑ v, μ l y v * C.oneSided M v := by
        rw [hswap]
        unfold oneSided E
        simp only [hl.bot]
        refine sum_congr rfl fun v _ => congrArg _ (sum_congr rfl fun u _ => ?_)
        rw [hM.symm]
      rw [h2]
      simp only [range_zero, sum_empty] at h1 ⊢
      linarith
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have i1 := ih k (l + 1) (by omega) (by omega) hl'
    have i2 := ih (k + 1) l (by omega) hk (by omega)
    have r1 := hl.pos k (by omega)
    have r2 := hl.pos l (by omega)
    -- both walks together lose at most `1` per unit of time
    have s1 : ∑ u, μ (k + 1) x u * C.L (fun a => ∑ v, μ (l + 1) y v * M a v) u =
        r k * (meetAt M μ x y (k + 1) (l + 1) - meetAt M μ x y k (l + 1)) :=
      hl.step k (by omega) x _
    have s2 : ∑ v, μ (l + 1) y v * C.L (fun b => ∑ u, μ (k + 1) x u * M u b) v =
        r l * (meetAt M μ x y (k + 1) (l + 1) - meetAt M μ x y (k + 1) l) := by
      rw [hswap, hswap]
      exact hl.step l (by omega) y _
    have hL1 : ∀ u, C.L (fun a => ∑ v, μ (l + 1) y v * M a v) u =
        ∑ v, μ (l + 1) y v * C.L (fun a => M a v) u := by
      intro u
      unfold L
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have hL2 : ∀ v, C.L (fun b => ∑ u, μ (k + 1) x u * M u b) v =
        ∑ u, μ (k + 1) x u * C.L (fun b => M u b) v := by
      intro v
      unfold L
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun u _ => by ring
    have hle : ∀ u v, C.L (fun a => M a v) u + C.L (fun b => M u b) v ≤ 1 := by
      intro u v
      by_cases h : u = v
      · subst h
        have e1 : C.L (fun a => M a u) u ≤ 0 := sum_nonpos fun a _ => by
          beta_reduce
          rw [hM.diag, zero_sub, mul_neg]
          exact neg_nonpos.2 (mul_nonneg (C.q_nonneg u a) (hM.nonneg a u))
        have e2 : C.L (fun b => M u b) u ≤ 0 := sum_nonpos fun a _ => by
          beta_reduce
          rw [hM.diag, zero_sub, mul_neg]
          exact neg_nonpos.2 (mul_nonneg (C.q_nonneg u a) (hM.nonneg u a))
        linarith
      · exact (hM.step u v h).le
    have hsum : ∑ u, μ (k + 1) x u * C.L (fun a => ∑ v, μ (l + 1) y v * M a v) u +
        ∑ v, μ (l + 1) y v * C.L (fun b => ∑ u, μ (k + 1) x u * M u b) v ≤ 1 := by
      have e1 : ∑ v, μ (l + 1) y v * C.L (fun b => ∑ u, μ (k + 1) x u * M u b) v =
          ∑ u, μ (k + 1) x u * ∑ v, μ (l + 1) y v * C.L (fun b => M u b) v := by
        simp only [hL2, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      simp only [hL1]
      rw [e1, ← sum_add_distrib]
      calc _ = ∑ u, μ (k + 1) x u * ∑ v, μ (l + 1) y v *
              (C.L (fun a => M a v) u + C.L (fun b => M u b) v) := by
            refine sum_congr rfl fun u _ => ?_
            rw [← mul_add, ← sum_add_distrib]
            exact congrArg _ (sum_congr rfl fun v _ => by ring)
        _ ≤ ∑ u, μ (k + 1) x u * ∑ v, μ (l + 1) y v * 1 :=
            sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hle u v) (hl.nonneg _ hl' y v)) (hl.nonneg _ hk x u)
        _ = 1 := by simp only [mul_one, hl.sum _ hl' y, hl.sum _ hk x]
    rw [s1, s2] at hsum
    -- the induction step
    rw [sum_range_succ] at i1 ⊢
    rw [sum_range_succ] at i2
    rw [sum_range_succ]
    set a := meetAt M μ x y (k + 1) (l + 1)
    set tk := ∑ j ∈ range k, 1 / r j
    set tl := ∑ j ∈ range l, 1 / r j
    have j1 := mul_le_mul_of_nonneg_left i1 r1.le
    have j2 := mul_le_mul_of_nonneg_left i2 r2.le
    have h1 : r k * (1 / r k) = 1 := mul_one_div_cancel r1.ne'
    have h2 : r l * (1 / r l) = 1 := mul_one_div_cancel r2.ne'
    have h3 : (r k + r l) * a ≤
        (r k + r l) * ((tk + 1 / r k + (tl + 1 / r l) + C.kemeny m) / 2) := by
      linear_combination hsum + j1 + j2 - (1 / 2) * h1 - (1 / 2) * h2
    exact le_of_mul_le_mul_left h3 (by linarith)

/-- **Two walks from any two places** meet within `3 / 2` of Kemeny's constant, if the mean time
down the ladder is at most Kemeny's constant. -/
theorem Ladder.meet_le (hl : C.Ladder N r μ) (hM : C.IsMeet M) (hm : C.IsHit m)
    (hr : ∑ j ∈ range N, 1 / r j ≤ C.kemeny m) (x y : V) : M x y ≤ 3 / 2 * C.kemeny m := by
  have h1 := hl.meetAt_le hM hm x y (N + N) N N rfl le_rfl le_rfl
  have h2 : meetAt M μ x y N N = M x y := by
    unfold meetAt
    simp only [hl.top, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [h2] at h1
  linarith

end Rev

end Coal
