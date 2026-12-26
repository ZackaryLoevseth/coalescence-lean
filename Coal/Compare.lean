module

public import Coal.Target

/-!
Merging walkers.  The state is the set of occupied places; at rate `q v y` the walker at `v` moves to
`y` and merges with the walker there, if there is one.  The probability that more than one walker is
left is at most the sum of the survival probabilities of hunted independent walkers.
-/

@[expose] public section

open Finset Function

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The set `A` after the walker at `v` has moved to `y`. -/
def mv (v y : V) (A : Finset V) : Finset V := A.image (update id v y)

/-- One step of length `δ` for merging walkers. -/
noncomputable def T (δ : ℝ) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  f A + δ * ∑ v, ∑ y, C.q v y * (f (mv v y A) - f A)

/-- `1` if there is more than one walker, and `0` otherwise. -/
def many (A : Finset V) : ℝ := if 1 < A.card then 1 else 0

/-- The probability that more than one walker is left after `n` steps. -/
noncomputable def left (δ : ℝ) : ℕ → Finset V → ℝ
  | 0 => many
  | n + 1 => C.T δ (left δ n)

variable {C} {δ : ℝ}

omit [Fintype V] in
theorem mv_of_notMem {v y : V} {A : Finset V} (hv : v ∉ A) : mv v y A = A := by
  unfold mv
  conv_rhs => rw [← image_id (s := A)]
  refine image_congr fun a ha => ?_
  rw [update_of_ne]
  rintro rfl
  exact hv ha

omit [Fintype V] in
theorem mv_mono (v y : V) {A B : Finset V} (h : A ⊆ B) : mv v y A ⊆ mv v y B := image_subset_image h

theorem T_eq (f : Finset V → ℝ) (A : Finset V) : C.T δ f A =
    (1 - δ * ∑ v, C.out v) * f A + δ * ∑ v, ∑ y, C.q v y * f (mv v y A) := by
  have : ∑ v, ∑ y, C.q v y * (f (mv v y A) - f A) =
      ∑ v, ∑ y, C.q v y * f (mv v y A) - (∑ v, C.out v) * f A := by
    unfold out
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  unfold T
  rw [this]
  ring

theorem T_mono (hδ : 0 ≤ δ) (hs : δ * ∑ v, C.out v ≤ 1) {f g : Finset V → ℝ} {A B : Finset V}
    (h0 : f A ≤ g B) (h1 : ∀ v y, f (mv v y A) ≤ g (mv v y B)) : C.T δ f A ≤ C.T δ g B := by
  rw [T_eq, T_eq]
  refine add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (mul_le_mul_of_nonneg_left ?_ hδ)
  exact sum_le_sum fun v _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h1 v y) (C.q_nonneg v y)

omit [Fintype V] [DecidableEq V] in
theorem many_mono {A B : Finset V} (h : A ⊆ B) : many A ≤ many B := by
  have := card_le_card h
  unfold many
  split_ifs <;> first | omega | norm_num

theorem left_mono (hδ : 0 ≤ δ) (hs : δ * ∑ v, C.out v ≤ 1) (n : ℕ) {A B : Finset V} (h : A ⊆ B) :
    C.left δ n A ≤ C.left δ n B := by
  induction n generalizing A B with
  | zero => exact many_mono h
  | succ n ih => exact T_mono hδ hs (ih h) fun v y => ih (mv_mono v y h)

theorem left_nonneg (hδ : 0 ≤ δ) (hs : δ * ∑ v, C.out v ≤ 1) (n : ℕ) (A : Finset V) :
    0 ≤ C.left δ n A := by
  have h1 := left_mono hδ hs n (empty_subset A)
  have h2 : C.left δ n ∅ = 0 := by
    induction n with
    | zero => simp [left, many]
    | succ n ih =>
      have h3 := ih (left_mono hδ hs n (empty_subset A))
      change C.T δ (C.left δ n) ∅ = 0
      unfold T
      simp [mv, h3]
  rwa [h2] at h1

/-! ### One move -/

theorem P_eq (F : (I → V) → ℝ) (x : I → V) : C.P δ F x =
    F x + δ * ∑ i, ∑ y, C.q (x i) y * (F (update x i y) - F x) := by
  have : ∑ i, C.LI i F x = -∑ i, ∑ y, C.q (x i) y * (F (update x i y) - F x) := by
    unfold LI
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring
  unfold P
  rw [this]
  ring

theorem P_mono (hδ : 0 ≤ δ) {O : ℝ} (hO : ∀ x, C.out x ≤ O) (hs : δ * (Fintype.card I * O) ≤ 1)
    {F G : (I → V) → ℝ} (h : ∀ x, F x ≤ G x) (x : I → V) : C.P δ F x ≤ C.P δ G x := by
  have e : ∀ F : (I → V) → ℝ, C.P δ F x = (1 - δ * ∑ i, C.out (x i)) * F x +
      δ * ∑ i, ∑ y, C.q (x i) y * F (update x i y) := by
    intro F
    have : ∑ i, ∑ y, C.q (x i) y * (F (update x i y) - F x) =
        ∑ i, ∑ y, C.q (x i) y * F (update x i y) - (∑ i, C.out (x i)) * F x := by
      unfold out
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    rw [P_eq, this]
    ring
  rw [e, e]
  have h1 : ∑ i, C.out (x i) ≤ Fintype.card I * O := by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => hO (x i)
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  refine add_le_add (mul_le_mul_of_nonneg_left (h x) (by linarith))
    (mul_le_mul_of_nonneg_left ?_ hδ)
  exact sum_le_sum fun i _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h _) (C.q_nonneg _ _)

theorem P_sum {κ : Type*} (s : Finset κ) (F : κ → (I → V) → ℝ) (x : I → V) :
    C.P δ (fun x => ∑ k ∈ s, F k x) x = ∑ k ∈ s, C.P δ (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P, LI]
  | insert a s ha ih =>
    have h1 : C.P δ (fun x => ∑ k ∈ insert a s, F k x) x =
        C.P δ (F a) x + C.P δ (fun x => ∑ k ∈ s, F k x) x := by
      simp only [sum_insert ha]
      unfold P
      simp only [C.LI_add, sum_add_distrib]
      ring
    rw [h1, ih, sum_insert ha]

omit [Fintype V] [Fintype I] in
/-- Moving one label moves at least as much as moving the merged walker. -/
theorem mv_subset (S : Finset I) (x : I → V) {i : I} (hi : i ∈ S) (y : V) :
    mv (x i) y (S.image x) ⊆ S.image (update x i y) := by
  intro a ha
  unfold mv at ha
  rw [mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [mem_image] at hb
  obtain ⟨k, hk, rfl⟩ := hb
  by_cases h : x k = x i
  · rw [h, update_self]
    exact mem_image.2 ⟨i, hi, update_self _ _ _⟩
  · rw [update_of_ne h]
    refine mem_image.2 ⟨k, hk, ?_⟩
    rw [update_of_ne]
    · rfl
    · rintro rfl
      exact h rfl

omit [Fintype V] [Fintype I] in
theorem image_subset_update (S : Finset I) (x : I → V) {i k : I} (hk : k ∈ S) (hki : k ≠ i)
    (h : x k = x i) (y : V) : S.image x ⊆ S.image (update x i y) := by
  intro a ha
  rw [mem_image] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  by_cases hli : l = i
  · subst hli
    exact mem_image.2 ⟨k, hk, by rw [update_of_ne hki, h]⟩
  · exact mem_image.2 ⟨l, hl, update_of_ne hli _ _⟩

/-- **Comparison for one step.** -/
theorem T_le_P (hδ : 0 ≤ δ) {f : Finset V → ℝ} (hf : ∀ A B, A ⊆ B → f A ≤ f B) (S : Finset I)
    (x : I → V) : C.T δ f (S.image x) ≤ C.P δ (fun x => f (S.image x)) x := by
  rw [P_eq]
  unfold T
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hδ) _
  set A := S.image x with hA
  set r : I → ℝ := fun i => ∑ y, C.q (x i) y * (f (S.image (update x i y)) - f A) with hr
  have h1 : ∑ v, ∑ y, C.q v y * (f (mv v y A) - f A) =
      ∑ v ∈ A, ∑ y, C.q v y * (f (mv v y A) - f A) := by
    refine (sum_subset (subset_univ A) fun v _ hv => ?_).symm
    refine sum_eq_zero fun y _ => ?_
    rw [mv_of_notMem hv, sub_self, mul_zero]
  have h2 : ∑ i, r i = ∑ i ∈ S, r i := by
    refine (sum_subset (subset_univ S) fun i _ hi => ?_).symm
    refine sum_eq_zero fun y _ => ?_
    have : S.image (update x i y) = A := image_congr fun k hk => by
      rw [update_of_ne]
      rintro rfl
      exact hi hk
    rw [this, sub_self, mul_zero]
  have h3 : ∑ i ∈ S, r i = ∑ v ∈ A, ∑ i ∈ S with x i = v, r i :=
    (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem x hi) r).symm
  rw [h1]
  change _ ≤ ∑ i, r i
  rw [h2, h3]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  have hmem : i ∈ S.filter fun k => x k = x i := mem_filter.2 ⟨hi, rfl⟩
  rw [← add_sum_erase _ _ hmem]
  have h4 : ∑ y, C.q (x i) y * (f (mv (x i) y A) - f A) ≤ r i :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hf _ _ (mv_subset S x hi y)) _) (C.q_nonneg _ _)
  have h5 : 0 ≤ ∑ k ∈ (S.filter fun k => x k = x i).erase i, r k := by
    refine sum_nonneg fun k hk => sum_nonneg fun y _ => mul_nonneg (C.q_nonneg _ _) ?_
    rw [mem_erase, mem_filter] at hk
    exact sub_nonneg.2 (hf _ _ (image_subset_update S x hi hk.1.symm hk.2.2.symm y))
  linarith

end Rev

end Coal
