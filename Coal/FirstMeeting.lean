import Coal.OneWalk

/-!
**The first meeting of `k` independent walks.**  If all of them start from the reversible law, then
the mean time until two of them are at the same place is at most Kemeny's constant divided by
`k (k - 1)`.
-/

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Statement -/

/-- Two of the walks are at the same place; `x i` is the place of the walk `i`. -/
def Met (ι V : Type*) : Set (ι → V) := {x | ∃ i j, i ≠ j ∧ x i = x j}

/-- **Independent walks**, `x i` the place of the walk `i`: each of them jumps from its place `v` to
`a` at rate `q v a`, whatever the others do. -/
noncomputable def walksRate [MeasurableSpace V] (C : Rev V) (x : ι → V) : Measure (ι → V) :=
  ∑ i, ∑ a, ENNReal.ofReal (C.q (x i) a) • Measure.dirac (update x i a)

/-- **The mean time until two of the walks are at the same place for the first time**, if they start
at the places `x`. -/
noncomputable def meetTime [MeasurableSpace V] [DiscreteMeasurableSpace V] (C : Rev V)
    (x : ι → V) : ℝ≥0∞ := meanHit (walksRate C) (Met ι V) x

/-! ### Functions of several places -/

namespace Rev

variable (C : Rev V)

/-- The mean under the law of independent places. -/
noncomputable def PE (F : (ι → V) → ℝ) : ℝ := ∑ x, (∏ i, C.pi (x i)) * F x

/-- Minus the generator of the walk `i`. -/
noncomputable def PL (i : ι) (F : (ι → V) → ℝ) (x : ι → V) : ℝ :=
  C.L (fun a => F (update x i a)) (x i)

omit [DecidableEq V] in
theorem PE_add (F H : (ι → V) → ℝ) : C.PE (fun x => F x + H x) = C.PE F + C.PE H := by
  simp only [PE, mul_add, sum_add_distrib]

omit [DecidableEq V] in
theorem PE_smul (c : ℝ) (F : (ι → V) → ℝ) : C.PE (fun x => c * F x) = c * C.PE F := by
  simp only [PE, mul_sum]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq V] in
theorem PE_sum {κ : Type*} (s : Finset κ) (F : κ → (ι → V) → ℝ) :
    C.PE (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, C.PE (F k) := by
  simp only [PE, mul_sum]
  exact sum_comm

omit [DecidableEq V] in
theorem PE_nonneg {F : (ι → V) → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ C.PE F :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _i _ => (C.pi_pos _).le) (h x)

/-- Put a new place for the walk `i`, and keep its old place aside. -/
def swapAt (i : ι) : ((ι → V) × V) ≃ ((ι → V) × V) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

omit [DecidableEq V] in
/-- The law of independent places stays the same if one place is drawn again. -/
theorem PE_draw (i : ι) (F : (ι → V) → ℝ) :
    C.PE F = C.PE fun x => C.E fun v => F (update x i v) := by
  have hw : ∀ (x : ι → V) (v : V), (∏ j, C.pi (update x i v j)) * C.pi (x i) =
      (∏ j, C.pi (x j)) * C.pi v := by
    intro x v
    have h1 : (fun j => C.pi (update x i v j)) = update (fun j => C.pi (x j)) i (C.pi v) := by
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [h1, prod_update_of_mem (mem_univ i),
      ← mul_prod_erase univ (fun j => C.pi (x j)) (mem_univ i), sdiff_singleton_eq_erase]
    ring
  have h1 : C.PE (fun x => C.E fun v => F (update x i v)) =
      ∑ p : (ι → V) × V, (∏ j, C.pi (p.1 j)) * C.pi p.2 * F (update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    unfold PE E
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [h1, ← Equiv.sum_comp (swapAt i)]
  have h2 : ∀ p : (ι → V) × V, (∏ j, C.pi ((swapAt i p).1 j)) * C.pi (swapAt i p).2 *
      F (update (swapAt i p).1 i (swapAt i p).2) = (∏ j, C.pi (p.1 j)) * C.pi p.2 * F p.1 := by
    intro p
    change (∏ j, C.pi (update p.1 i p.2 j)) * C.pi (p.1 i) *
      F (update (update p.1 i p.2) i (p.1 i)) = _
    rw [hw, update_idem, update_eq_self]
  simp only [h2]
  rw [Fintype.sum_prod_type]
  unfold PE
  refine sum_congr rfl fun x _ => ?_
  simp only
  rw [← sum_mul, ← mul_sum, C.pi_sum, mul_one]

omit [Fintype ι] in
omit [DecidableEq V] in
theorem PL_update (i : ι) (F : (ι → V) → ℝ) (x : ι → V) (v : V) :
    C.PL i F (update x i v) = C.L (fun a => F (update x i a)) v := by
  unfold PL
  simp only [update_idem, update_self]

theorem PL_symm (i : ι) (F H : (ι → V) → ℝ) :
    C.PE (fun x => F x * C.PL i H x) = C.PE fun x => H x * C.PL i F x := by
  rw [C.PE_draw i, C.PE_draw i fun x => H x * C.PL i F x]
  simp only [PL_update]
  refine congrArg C.PE (funext fun x => ?_)
  exact C.form_symm (fun v => F (update x i v)) fun v => H (update x i v)

theorem PL_nonneg (i : ι) (F : (ι → V) → ℝ) : 0 ≤ C.PE fun x => F x * C.PL i F x := by
  rw [C.PE_draw i]
  simp only [PL_update]
  exact C.PE_nonneg fun x => C.form_nonneg fun v => F (update x i v)

omit [Fintype ι] in
theorem PL_add (i : ι) (F H : (ι → V) → ℝ) (x : ι → V) :
    C.PL i (fun x => F x + H x) x = C.PL i F x + C.PL i H x :=
  C.L_add _ _ _

omit [Fintype ι] in
theorem PL_smul (i : ι) (c : ℝ) (F : (ι → V) → ℝ) (x : ι → V) :
    C.PL i (fun x => c * F x) x = c * C.PL i F x :=
  C.L_smul _ _ _

omit [DecidableEq V] [Fintype ι] in
theorem PL_sum {κ : Type*} (i : ι) (s : Finset κ) (F : κ → (ι → V) → ℝ) (x : ι → V) :
    C.PL i (fun x => ∑ k ∈ s, F k x) x = ∑ k ∈ s, C.PL i (F k) x := by
  unfold PL L
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib, mul_sum]

omit [DecidableEq V] in
theorem PE_const (c : ℝ) : C.PE (fun _ : ι → V => c) = c := by
  have h1 := prod_univ_sum (fun _ : ι => (univ : Finset V)) fun _ v => C.pi v
  simp only [C.pi_sum, prod_const_one, Fintype.piFinset_univ] at h1
  unfold PE
  rw [← sum_mul, ← h1, one_mul]

variable {C} {m : V → V → ℝ}

theorem IsHit.L_green (hm : C.IsHit m) (x y : V) :
    C.L (fun a => C.green m a y) x = (if x = y then 1 else 0) / C.pi y - 1 := by
  have h1 : C.L (fun a => C.green m a y) x = -C.L (fun a => m a y) x := by
    unfold L green
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, hm.L_eq y x]
  ring

/-- The kernel at the places of two different walks. -/
theorem IsHit.sum_PL_green (hm : C.IsHit m) {i j : ι} (h : i ≠ j) (x : ι → V) :
    ∑ l, C.PL l (fun x => C.green m (x i) (x j)) x =
      2 * ((if x i = x j then 1 else 0) / C.pi (x i) - 1) := by
  rw [Fintype.sum_eq_add i j h]
  · have h1 : C.PL i (fun x => C.green m (x i) (x j)) x =
        (if x i = x j then 1 else 0) / C.pi (x i) - 1 := by
      unfold PL
      simp only [update_self, update_of_ne h.symm]
      rw [hm.L_green]
      by_cases hx : x i = x j
      · rw [hx]
      · rw [ite_eq_right hx, zero_div, zero_div]
    have h2 : C.PL j (fun x => C.green m (x i) (x j)) x =
        (if x i = x j then 1 else 0) / C.pi (x i) - 1 := by
      unfold PL
      simp only [update_self, update_of_ne h]
      rw [show (fun a => C.green m (x i) a) = fun a => C.green m a (x i) from
        funext fun a => hm.green_symm _ _, hm.L_green]
      simp only [eq_comm]
    rw [h1, h2]
    ring
  · intro l hl
    unfold PL L
    refine sum_eq_zero fun a _ => ?_
    simp only [update_of_ne (Ne.symm hl.1), update_of_ne (Ne.symm hl.2), sub_self, mul_zero]

/-- The sum of the kernel over all ordered pairs of walks. -/
noncomputable def pairs (C : Rev V) (m : V → V → ℝ) (x : ι → V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else C.green m (x i) (x j)

/-- The ordered pairs of walks at the same place `v`, each with the weight `1 / π v`. -/
noncomputable def same (C : Rev V) (x : ι → V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (if x i = x j then 1 else 0) / C.pi (x i)

omit [DecidableEq V] in
theorem PE_draw_green (m : V → V → ℝ) {i j : ι} (h : i ≠ j) :
    C.PE (fun x : ι → V => C.green m (x i) (x j)) = 0 := by
  rw [C.PE_draw i]
  simp only [update_self, update_of_ne h.symm, E_green]
  exact C.PE_const 0

omit [DecidableEq V] in
theorem PE_pairs (m : V → V → ℝ) : C.PE (C.pairs (ι := ι) m) = 0 := by
  change C.PE (fun x : ι → V => ∑ i, ∑ j, if i = j then 0 else C.green m (x i) (x j)) = 0
  rw [C.PE_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [C.PE_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · simp only [h, ite_true]
    exact C.PE_const 0
  · simp only [h, ite_false]
    exact C.PE_draw_green m h

theorem IsHit.sum_PL_pairs (hm : C.IsHit m) (x : ι → V) :
    ∑ l, C.PL l (C.pairs m) x =
      2 * C.same x - 2 * ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) := by
  have h1 : ∀ l, C.PL l (C.pairs m) x = ∑ i, ∑ j,
      C.PL l (fun x => if i = j then 0 else C.green m (x i) (x j)) x := by
    intro l
    change C.PL l (fun x => ∑ i, ∑ j, if i = j then 0 else C.green m (x i) (x j)) x = _
    rw [C.PL_sum]
    exact sum_congr rfl fun i _ => C.PL_sum l univ _ x
  have h2 : ∀ i j, ∑ l, C.PL l (fun x => if i = j then 0 else C.green m (x i) (x j)) x =
      2 * (if i = j then 0 else (if x i = x j then 1 else 0) / C.pi (x i)) -
        2 * (1 - if i = j then 1 else 0) := by
    intro i j
    by_cases h : i = j
    · simp only [h, ite_true]
      simp [PL, L]
    · simp only [h, ite_false]
      rw [hm.sum_PL_green h]
      ring
  have h3 : ∑ l, C.PL l (C.pairs m) x = ∑ i, ∑ j, ∑ l,
      C.PL l (fun x => if i = j then 0 else C.green m (x i) (x j)) x := by
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [h3]
  simp only [h2, sum_sub_distrib, ← mul_sum]
  unfold same
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, ite_true]
  ring

/-- Weighing with one over `π` where two walks are at the same place means putting one walk to the
place of the other. -/
theorem PE_same_place {i j : ι} (h : i ≠ j) (F : (ι → V) → ℝ) :
    C.PE (fun x => F x * ((if x i = x j then 1 else 0) / C.pi (x i))) =
      C.PE fun x => F (update x i (x j)) := by
  rw [C.PE_draw i]
  refine congrArg C.PE (funext fun x => ?_)
  simp only [update_self, update_of_ne h.symm]
  unfold E
  rw [sum_eq_single (x j)]
  · have := C.pi_pos (x j)
    simp only [ite_true]
    field_simp
  · intro v _ hv
    simp [hv]
  · exact fun h => absurd (mem_univ _) h

theorem IsHit.PE_pairs_update (hm : C.IsHit m) {i j : ι} (h : i ≠ j) :
    C.PE (fun x : ι → V => C.pairs m (update x i (x j))) = 2 * C.kemeny m := by
  have hK : C.PE (fun x : ι → V => C.far m (x j)) = C.kemeny m := by
    rw [C.PE_draw j]
    simp only [update_self]
    rw [show C.E (fun v => C.far m v) = C.kemeny m from hm.E_far]
    exact C.PE_const _
  have h1 : ∀ a b, C.PE (fun x : ι → V => if a = b then 0 else
      C.green m (update x i (x j) a) (update x i (x j) b)) =
        (if a = i then if b = j then C.kemeny m else 0 else 0) +
          if a = j then if b = i then C.kemeny m else 0 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, C.PE_const]
      by_cases ha : a = i
      · subst ha
        simp [h]
      · simp [ha]
    · simp only [hab, ite_false]
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = j
        · subst hb
          simp only [update_self, update_of_ne h.symm, hm.green_diag, hK, h, ite_true, ite_false,
            add_zero]
        · simp only [update_self, update_of_ne (Ne.symm hab), hb, h, ite_true, ite_false, add_zero]
          rw [show (fun x : ι → V => C.green m (x j) (x b)) = fun x => C.green m (x b) (x j) from
            funext fun x => hm.green_symm _ _]
          exact C.PE_draw_green m hb
      · by_cases hb : b = i
        · subst hb
          by_cases ha' : a = j
          · subst ha'
            simp only [update_self, update_of_ne ha, hm.green_diag, hK, ha, ite_true, ite_false,
              zero_add]
          · simp only [update_self, update_of_ne ha, ha, ha', ite_false, add_zero]
            exact C.PE_draw_green m ha'
        · simp only [update_of_ne ha, update_of_ne hb, ha, hb, ite_false, ite_self, add_zero]
          exact C.PE_draw_green m hab
  change C.PE (fun x : ι → V => ∑ a, ∑ b, if a = b then 0 else
    C.green m (update x i (x j) a) (update x i (x j) b)) = _
  have h2 : ∀ (c : ℝ) (i j : ι), ∑ a, ∑ b, (if a = i then if b = j then c else 0 else 0) = c := by
    intro c i j
    rw [Fintype.sum_eq_single i fun a ha => by simp [ha]]
    simp
  rw [C.PE_sum]
  simp only [C.PE_sum, h1, sum_add_distrib, h2]
  ring

/-! ### The mean first meeting time -/

/-- `u x` solves the first-step equations for the mean time until two of the walks that start at the
places `x` are at the same place. -/
structure IsFirst (C : Rev V) (u : (ι → V) → ℝ) : Prop where
  met : ∀ x ∈ Met ι V, u x = 0
  step : ∀ x ∉ Met ι V, ∑ i, C.PL i u x = 1

omit [DecidableEq ι] in
theorem same_of_not_met [DecidableEq ι] {x : ι → V} (hx : x ∉ Met ι V) : C.same x = 0 := by
  unfold same
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right fun h' => hx ⟨i, j, h, h'⟩, zero_div]

/-- **The first meeting of `k` walks from the reversible law** (Proposition 4.2 of the paper), for
the solution of the first-step equations. -/
theorem IsFirst.mean_le {u : (ι → V) → ℝ} (hu : C.IsFirst u) (hm : C.IsHit m)
    (hk : 2 ≤ Fintype.card ι) :
    C.PE u ≤ C.kemeny m / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) := by
  set N : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι - 1) with hN
  have hk' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hN0 : 0 < N := by
    rw [hN]
    nlinarith
  -- `Φ = pairs / (2 N)`, so that `Φ` decreases at rate `1` when no two walks are together
  let Φ : (ι → V) → ℝ := fun x => 1 / (2 * N) * C.pairs m x
  let w : (ι → V) → ℝ := fun x => u x + Φ x
  have hΦ : ∀ x, ∑ l, C.PL l Φ x = C.same x / N - 1 := by
    intro x
    have h1 : ∀ l, C.PL l Φ x = 1 / (2 * N) * C.PL l (C.pairs m) x := fun l => C.PL_smul l _ _ x
    simp only [h1, ← mul_sum]
    rw [hm.sum_PL_pairs, ← hN]
    field_simp
  have hw : ∀ x, ∑ l, C.PL l w x = ∑ l, C.PL l u x + (C.same x / N - 1) := by
    intro x
    rw [← hΦ, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => C.PL_add l _ _ x
  -- a sum over the walks can be moved
  have hsymm : ∀ F H : (ι → V) → ℝ, C.PE (fun x => F x * ∑ l, C.PL l H x) =
      C.PE fun x => H x * ∑ l, C.PL l F x := by
    intro F H
    simp only [mul_sum]
    rw [C.PE_sum, C.PE_sum]
    exact sum_congr rfl fun l _ => C.PL_symm l F H
  have hpos : 0 ≤ C.PE fun x => w x * ∑ l, C.PL l w x := by
    simp only [mul_sum]
    rw [C.PE_sum]
    exact sum_nonneg fun l _ => C.PL_nonneg l w
  have h1 : (fun x => w x * ∑ l, C.PL l w x) = fun x => Φ x * ∑ l, C.PL l w x := by
    funext x
    by_cases hx : x ∈ Met ι V
    · change (u x + Φ x) * _ = _
      rw [hu.met x hx, zero_add]
    · rw [hw, hu.step x hx, same_of_not_met hx]
      ring
  have h2 : (fun x => w x * ∑ l, C.PL l Φ x) =
      fun x => (-1) * u x + (1 / N * (Φ x * C.same x) + (-1) * Φ x) := by
    funext x
    rw [hΦ]
    change (u x + Φ x) * _ = _
    by_cases hx : x ∈ Met ι V
    · rw [hu.met x hx]
      ring
    · rw [same_of_not_met hx]
      ring
  have h3 : C.PE Φ = 0 := by
    change C.PE (fun x => 1 / (2 * N) * C.pairs m x) = 0
    rw [C.PE_smul, show C.PE (fun x : ι → V => C.pairs m x) = 0 from C.PE_pairs m, mul_zero]
  have h4 : C.PE (fun x => Φ x * C.same x) = C.kemeny m := by
    have e1 : (fun x => Φ x * C.same x) = fun x => ∑ i, ∑ j, 1 / (2 * N) *
        if i = j then 0 else C.pairs m x * ((if x i = x j then 1 else 0) / C.pi (x i)) := by
      funext x
      change 1 / (2 * N) * C.pairs m x * C.same x = _
      unfold same
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have e2 : ∀ i j, C.PE (fun x : ι → V => 1 / (2 * N) * if i = j then 0 else
        C.pairs m x * ((if x i = x j then 1 else 0) / C.pi (x i))) =
          C.kemeny m / N * (1 - if i = j then 1 else 0) := by
      intro i j
      rw [C.PE_smul]
      by_cases h : i = j
      · simp only [h, ite_true]
        rw [C.PE_const]
        ring
      · simp only [h, ite_false]
        rw [PE_same_place h, hm.PE_pairs_update h]
        field_simp
        ring
    have e3 : C.PE (fun x : ι → V => ∑ i, ∑ j, 1 / (2 * N) * if i = j then 0 else
        C.pairs m x * ((if x i = x j then 1 else 0) / C.pi (x i))) =
          ∑ i : ι, ∑ j, C.kemeny m / N * (1 - if i = j then 1 else 0) := by
      rw [C.PE_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [C.PE_sum]
      exact sum_congr rfl fun j _ => e2 i j
    rw [e1, e3]
    simp only [← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, ite_true]
    rw [show (Fintype.card ι : ℝ) * Fintype.card ι - Fintype.card ι = N by rw [hN]; ring]
    field_simp
  rw [h1, hsymm, h2, C.PE_add, C.PE_smul, C.PE_add, C.PE_smul, C.PE_smul, h4,
    show C.PE (fun x => Φ x) = 0 from h3, show C.PE (fun x => u x) = C.PE u from rfl] at hpos
  have h5 : C.kemeny m / N = 1 / N * C.kemeny m := by ring
  rw [h5]
  linarith

end Rev

/-! ### The random processes -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

omit [DecidableEq V] in
theorem lintegral_walksRate (C : Rev V) (x : ι → V) (f : (ι → V) → ℝ≥0∞) :
    ∫⁻ y, f y ∂walksRate C x = ∑ i, ∑ a, ENNReal.ofReal (C.q (x i) a) * f (update x i a) := by
  unfold walksRate
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun v _ => ?_
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun y _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem walksRate_univ (C : Rev V) (x : ι → V) :
    walksRate C x Set.univ = ENNReal.ofReal (∑ i, C.out (x i)) := by
  have h := lintegral_walksRate C x fun _ => 1
  rw [lintegral_one] at h
  rw [h, ENNReal.ofReal_sum_of_nonneg fun v _ => Rev.out_nonneg _]
  refine sum_congr rfl fun v _ => ?_
  unfold Rev.out
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => C.q_nonneg _ y]
  simp

theorem walks_ne_top (C : Rev V) (x : ι → V) : walksRate C x Set.univ ≠ ∞ := by
  rw [walksRate_univ]
  exact ENNReal.ofReal_ne_top

omit [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The generator in terms of the rates. -/
theorem sum_PL_eq (C : Rev V) (F : (ι → V) → ℝ) (x : ι → V) :
    ∑ i, C.PL i F x = (∑ i, C.out (x i)) * F x - ∑ i, ∑ a, C.q (x i) a * F (update x i a) := by
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Rev.PL Rev.L Rev.out
  simp only [update_eq_self]
  rw [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem meetTime_of_met (C : Rev V) {x : ι → V} (hx : x ∈ Met ι V) : meetTime C x = 0 := by
  unfold meetTime
  rw [meanHit_eq_spent (walks_ne_top C), mean_spent_of_mem (walks_ne_top C) hx]

variable {C : Rev V}

/-- A function that decreases at a rate of at least `1` as long as no two walks have met bounds the
mean first meeting time. -/
theorem meetTime_le_of {F : (ι → V) → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (hF : ∀ x ∉ Met ι V, 1 ≤ ∑ i, C.PL i F x) (x : ι → V) :
    meetTime C x ≤ ENNReal.ofReal (F x) := by
  refine meanHit_le (F := fun x => ENNReal.ofReal (F x)) (walks_ne_top C) (fun x hx _ => ?_) x
  have h1 := hF x hx
  rw [sum_PL_eq] at h1
  have h2 : 0 ≤ ∑ i, ∑ a, C.q (x i) a * F (update x i a) :=
    sum_nonneg fun v _ => sum_nonneg fun y _ => mul_nonneg (C.q_nonneg _ y) (h0 _)
  have h3 : ∫⁻ y, ENNReal.ofReal (F y) ∂walksRate C x =
      ENNReal.ofReal (∑ i, ∑ a, C.q (x i) a * F (update x i a)) := by
    rw [lintegral_walksRate, ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun y _ =>
      mul_nonneg (C.q_nonneg _ y) (h0 _)]
    refine sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (C.q_nonneg _ y) (h0 _)]
    exact sum_congr rfl fun y _ => (ENNReal.ofReal_mul (C.q_nonneg _ y)).symm
  rw [h3, walksRate_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2,
    ← ENNReal.ofReal_mul (sum_nonneg fun v _ => Rev.out_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The mean meeting time of two given walks decreases at rate `1` until they meet. -/
theorem sum_PL_pair {M : V → V → ℝ} (hM : C.IsMeet M) {i j : ι} (h : i ≠ j) {x : ι → V}
    (hx : x i ≠ x j) : ∑ l, C.PL l (fun x => M (x i) (x j)) x = 1 := by
  rw [Fintype.sum_eq_add i j h, ← hM.step _ _ hx]
  · unfold Rev.PL
    simp only [update_self, update_of_ne h, update_of_ne h.symm]
  · intro l hl
    unfold Rev.PL Rev.L
    refine sum_eq_zero fun a _ => ?_
    simp only [update_of_ne (Ne.symm hl.1), update_of_ne (Ne.symm hl.2), sub_self, mul_zero]

/-- The first meeting of all walks comes no later, in the mean, than the meeting of two given
walks. -/
theorem meetTime_le_pair (hC : C.Irreducible) {i j : ι} (h : i ≠ j) (x : ι → V) :
    meetTime C x ≤ mergeTime C {x i, x j} := by
  have hfin : ∀ x y, mergeTime C {x, y} ≠ ∞ := fun x y => (mergeTime_lt_top hC _).ne
  have h1 := meetTime_le_of (C := C) (F := fun x : ι → V => (mergeTime C {x i, x j}).toReal)
    (fun x => ENNReal.toReal_nonneg) (fun x hx => ?_) x
  · rwa [ENNReal.ofReal_toReal (hfin _ _)] at h1
  · exact (sum_PL_pair (isMeet hC) h fun h' => hx ⟨i, j, h, h'⟩).ge

/-- The mean first meeting times solve the first-step equations. -/
theorem isFirst (hC : C.Irreducible) (hk : 2 ≤ Fintype.card ι) :
    C.IsFirst fun x : ι → V => (meetTime C x).toReal := by
  obtain ⟨i₀, j₀, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hfin : ∀ x : ι → V, meetTime C x ≠ ∞ := fun x =>
    ne_top_of_le_ne_top (mergeTime_lt_top hC _).ne (meetTime_le_pair hC hij x)
  refine ⟨fun x hx => by rw [meetTime_of_met C hx, ENNReal.toReal_zero], fun x hx => ?_⟩
  have hout : 0 < ∑ i, C.out (x i) := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => Rev.out_nonneg _) fun h => ?_
    have h1 := sum_PL_pair (isMeet hC) hij fun h' => hx ⟨i₀, j₀, hij, h'⟩
    have h2 : ∀ i, ∀ a, C.q (x i) a = 0 := by
      intro i a
      have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => Rev.out_nonneg (C := C) (x i)).1 h.symm i
        (mem_univ i)
      unfold Rev.out at h3
      exact (sum_eq_zero_iff_of_nonneg fun a _ => C.q_nonneg (x i) a).1 h3 a (mem_univ a)
    rw [sum_eq_zero fun l _ => by
      unfold Rev.PL Rev.L
      exact sum_eq_zero fun a _ => by rw [h2, zero_mul]] at h1
    exact zero_ne_one h1
  have hne : walksRate C x Set.univ ≠ 0 := by
    rw [walksRate_univ]
    exact (ENNReal.ofReal_pos.2 hout).ne'
  have h1 := meanHit_balance (walks_ne_top C) hx hne
  rw [lintegral_walksRate, walksRate_univ] at h1
  change ENNReal.ofReal (∑ i, C.out (x i)) * meetTime C x =
    1 + ∑ i, ∑ a, ENNReal.ofReal (C.q (x i) a) * meetTime C (update x i a) at h1
  have hf : ∀ i, ∀ a ∈ (univ : Finset V),
      ENNReal.ofReal (C.q (x i) a) * meetTime C (update x i a) ≠ ∞ :=
    fun i a _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hout.le, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 (hf i)), ENNReal.toReal_one,
    ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 (hf i)] at h2
  simp only [ENNReal.toReal_sum (hf _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (C.q_nonneg _ _)] at h2
  rw [sum_PL_eq]
  linarith

/-- **The first meeting of `k` independent walks from the reversible law** (Proposition 4.2 of the
paper).  For every finite reversible chain, the mean time until two of `k ≥ 2` independent walks
are at the same place, all started from the reversible law, is at most Kemeny's constant divided by
`k (k - 1)`.  The walks are indexed by the elements of `ι`. -/
theorem sum_meetTime_le (C : Rev V) (hk : 2 ≤ Fintype.card ι) :
    ∑ x : ι → V, ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
      kemenyTime C / (Fintype.card ι * (Fintype.card ι - 1) : ℕ) := by
  have hN : 0 < Fintype.card ι * (Fintype.card ι - 1) := Nat.mul_pos (by omega) (by omega)
  by_cases h : kemenyTime C = ∞
  · rw [h, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact le_top
  have hC := irreducible_of_kemeny h
  obtain ⟨m, hm⟩ := exists_isHit hC
  obtain ⟨i₀, j₀, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hfin : ∀ x : ι → V, meetTime C x ≠ ∞ := fun x =>
    ne_top_of_le_ne_top (mergeTime_lt_top hC _).ne (meetTime_le_pair hC hij x)
  have h1 := (isFirst (ι := ι) hC hk).mean_le hm hk
  have hp : ∀ x : ι → V, 0 ≤ ∏ i, C.pi (x i) := fun x => prod_nonneg fun i _ => (C.pi_pos _).le
  have h2 : ∑ x : ι → V, ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x =
      ENNReal.ofReal (C.PE fun x : ι → V => (meetTime C x).toReal) := by
    unfold Rev.PE
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hp x) ENNReal.toReal_nonneg]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (hp x), ENNReal.ofReal_toReal (hfin x)]
  have h3 : ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [h2, kemenyTime_eq_ofReal hm hC, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), h3]
  exact ENNReal.ofReal_le_ofReal h1

end Coal
