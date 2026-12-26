module

public import Coal.Compare

/-!
The walkers are split into groups `g i = 0, 1, 2, …`; group `0` is a single walker, the leader.
Time is split into intervals.  In interval `j` the walkers of group `j` hunt all walkers of higher
groups.  The intervals come in the order `J, J - 1, …, 0`, so that a group has done its hunting
before it is hunted itself.
-/

@[expose] public section

open Finset Function

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Rev V} {h : V → ℝ} {δ : ℝ}
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The walkers that hunt walker `k` in interval `j`. -/
def grp (g : I → ℕ) (j : ℕ) (k : I) : Finset I := if j < g k then univ.filter fun i => g i = j else ∅

/-- The survival probability of walker `k` during the intervals `j, …, 0`, of `n j, …, n 0` steps. -/
noncomputable def surv (C : Rev V) (δ : ℝ) (g : I → ℕ) (n : ℕ → ℕ) : ℕ → I → (I → V) → ℝ
  | 0, k => C.hunt δ (grp g 0 k) k (fun _ => 1) (n 0)
  | j + 1, k => C.hunt δ (grp g (j + 1) k) k (surv C δ g n j k) (n (j + 1))

omit [Fintype V] in
/-- Taking away the walkers that are at the same place as one of their hunters does not change the
set of occupied places. -/
theorem kill_compare {Φ : Finset V → ℝ} {F : I → (I → V) → ℝ} {g : I → ℕ} {j : ℕ}
    (hΦ : ∀ S : Finset I, (∀ i, g i ≤ j → i ∈ S) → ∀ x : I → V,
      Φ (S.image x) ≤ ∑ k ∈ S with 0 < g k, F k x)
    (S : Finset I) (hS : ∀ i, g i ≤ j → i ∈ S) (x : I → V) :
    Φ (S.image x) ≤ ∑ k ∈ S with 0 < g k, kill (grp g j k) k (F k) x := by
  classical
  set dead : I → Prop := fun k => ∃ i ∈ grp g j k, x i = x k with hdead
  have hd : ∀ i, g i ≤ j → ¬ dead i := by
    rintro i hi ⟨k, hk, -⟩
    unfold grp at hk
    rw [ite_eq_right (by omega)] at hk
    simp at hk
  have hS' : ∀ i, g i ≤ j → i ∈ S.filter fun k => ¬ dead k := fun i hi =>
    mem_filter.2 ⟨hS i hi, hd i hi⟩
  have himg : (S.filter fun k => ¬ dead k).image x = S.image x := by
    refine Subset.antisymm (image_subset_image (filter_subset _ _)) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
    by_cases hk' : dead k
    · obtain ⟨i, hi, hik⟩ := hk'
      have hij : g i = j := by
        unfold grp at hi
        split_ifs at hi
        · exact (mem_filter.1 hi).2
        · simp at hi
      exact mem_image.2 ⟨i, hS' i hij.le, hik⟩
    · exact mem_image.2 ⟨k, mem_filter.2 ⟨hk, hk'⟩, rfl⟩
  have h1 := hΦ _ hS' x
  rw [himg, filter_comm, sum_filter] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  unfold kill
  by_cases hk' : dead k
  · rw [ite_eq_right (not_not.2 hk'), ite_eq_left hk']
  · rw [ite_eq_left hk', ite_eq_right hk']

/-- Smallness conditions for the step length. -/
structure Tiny (C : Rev V) (δ : ℝ) (I : Type*) [Fintype I] (O : ℝ) : Prop where
  pos : 0 < δ
  out_le : ∀ x, C.out x ≤ O
  walkers : δ * (O * (1 + 2 * Fintype.card I)) ≤ 1
  sites : δ * ∑ v, C.out v ≤ 1

theorem Tiny.card_mul {O : ℝ} [Nonempty V] (ht : C.Tiny δ I O) : δ * (Fintype.card I * O) ≤ 1 := by
  obtain ⟨z⟩ := ‹Nonempty V›
  have hO : 0 ≤ O := (out_nonneg z).trans (ht.out_le z)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.pos.le) ht.walkers
  have : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  nlinarith

theorem hunt_compare [Nonempty V] {O : ℝ} (ht : C.Tiny δ I O) {F : I → (I → V) → ℝ} {g : I → ℕ}
    {j m : ℕ} (hF : ∀ S : Finset I, (∀ i, g i ≤ j → i ∈ S) → ∀ x : I → V,
      C.left δ m (S.image x) ≤ ∑ k ∈ S with 0 < g k, F k x) (n : ℕ) :
    ∀ S : Finset I, (∀ i, g i ≤ j → i ∈ S) → ∀ x : I → V,
      C.left δ (m + n) (S.image x) ≤ ∑ k ∈ S with 0 < g k, C.hunt δ (grp g j k) k (F k) n x := by
  induction n with
  | zero => exact kill_compare hF
  | succ n ih =>
    refine kill_compare (Φ := C.left δ (m + (n + 1)))
      (F := fun k => C.P δ (C.hunt δ (grp g j k) k (F k) n)) fun S hS x => ?_
    rw [← P_sum]
    refine (T_le_P ht.pos.le (fun A B hAB => left_mono ht.pos.le ht.sites (m + n) hAB) S x).trans ?_
    exact P_mono ht.pos.le ht.out_le ht.card_mul (fun x => ih S hS x) x

/-- **Comparison.**  The probability that more than one walker is left is at most the sum of the
survival probabilities. -/
theorem left_le_surv [Nonempty V] {O : ℝ} (ht : C.Tiny δ I O) {g : I → ℕ}
    (hg0 : ∀ i k, g i = 0 → g k = 0 → i = k) (n : ℕ → ℕ) (j : ℕ) :
    ∀ S : Finset I, (∀ i, g i ≤ j → i ∈ S) → ∀ x : I → V,
      C.left δ (∑ i ∈ range (j + 1), n i) (S.image x) ≤
        ∑ k ∈ S with 0 < g k, C.surv δ g n j k x := by
  induction j with
  | zero =>
    have h1 := hunt_compare (m := 0) (j := 0) ht (F := fun _ _ => 1) (g := g) (fun S _ x => ?_) (n 0)
    · simpa [surv] using h1
    · change many (S.image x) ≤ _
      unfold many
      split_ifs with hc
      · have hne : (S.filter fun k => 0 < g k).Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
          have h2 : S.card ≤ 1 := card_le_one.2 fun a ha b hb =>
            hg0 a b (by have := hne ha; omega) (by have := hne hb; omega)
          have := card_image_le (s := S) (f := x)
          omega
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hne.card_pos
      · exact sum_nonneg fun _ _ => zero_le_one
  | succ j ih =>
    rw [sum_range_succ]
    exact hunt_compare ht (F := C.surv δ g n j) (g := g) (j := j + 1)
      (fun S hS x => ih S (fun i hi => hS i (by omega)) x) (n (j + 1))

/-! ### The mean of the survival probabilities -/

theorem Good.rms_surv_le (hg : C.Good h) {O : ℝ} (ht : C.Tiny δ I O) {J : ℕ}
    (hs : C.Small h δ J) {g : I → ℕ}
    (hcard : ∀ j ≤ J, (univ.filter fun i => g i = j).card = C.hunters h j) (k : I) (j : ℕ)
    (hj : j ≤ J) (hjk : j < g k) (z : V) :
    C.rms k (C.surv δ g (C.steps h δ) j k) z ≤ C.u h δ j z := by
  have hk : ∀ j, j < g k → k ∉ univ.filter fun i => g i = j := fun j hj hk => by
    have := (mem_filter.1 hk).2
    omega
  induction j generalizing z with
  | zero =>
    have h1 := hg.rms_hunt_le (k := k) (H := univ.filter fun i => g i = 0) ht.pos.le ht.out_le
      ht.walkers (hk 0 hjk) (by rw [hcard 0 hj]; exact hs.2 0 hj) (fun _ => 1) (g := fun _ => 1)
      (fun z => by
        unfold rms
        simp only [one_pow, C.EI_const, Real.sqrt_one, le_refl]) (C.steps h δ 0) z
    rw [hcard 0 hj] at h1
    have e1 : C.surv δ g (C.steps h δ) 0 k =
        C.hunt δ (univ.filter fun i => g i = 0) k (fun _ => 1) (C.steps h δ 0) := by
      simp only [surv, grp, hjk, ite_true]
    have e2 : C.u h δ 0 = (C.M h δ ((C.hunters h 0 : ℕ) : ℝ) ^ C.steps h δ 0) fun _ => 1 := by
      simp only [u, hunters, Nat.cast_one]
    rw [e1, e2]
    exact h1
  | succ j ih =>
    have h1 := hg.rms_hunt_le (k := k) (H := univ.filter fun i => g i = j + 1) ht.pos.le ht.out_le
      ht.walkers (hk _ hjk) (by rw [hcard _ hj]; exact hs.2 _ hj) (C.surv δ g (C.steps h δ) j k)
      (g := C.u h δ j) (fun z => ih (by omega) (by omega) z) (C.steps h δ (j + 1)) z
    rw [hcard _ hj] at h1
    have e1 : C.surv δ g (C.steps h δ) (j + 1) k = C.hunt δ (univ.filter fun i => g i = j + 1) k
        (C.surv δ g (C.steps h δ) j k) (C.steps h δ (j + 1)) := by
      simp only [surv, grp, hjk, ite_true]
    rw [e1]
    exact h1

theorem Good.EI_surv_le (hg : C.Good h) {O : ℝ} (ht : C.Tiny δ I O) {J : ℕ}
    (hs : C.Small h δ J) {g : I → ℕ}
    (hcard : ∀ j ≤ J, (univ.filter fun i => g i = j).card = C.hunters h j) (k : I) (l : ℕ)
    (hl : g k = l + 1) (j : ℕ) (hj : j ≤ J) (hlj : l ≤ j) :
    C.EI (C.surv δ g (C.steps h δ) j k) ≤ C.E (C.u h δ l) := by
  induction j with
  | zero =>
    have : l = 0 := by omega
    subst this
    exact (EI_le_rms k _).trans (C.E_mono (hg.rms_surv_le ht hs hcard k 0 hj (by omega)))
  | succ j ih =>
    rcases Nat.lt_or_ge j l with h1 | h1
    · have : l = j + 1 := by omega
      subst this
      exact (EI_le_rms k _).trans (C.E_mono (hg.rms_surv_le ht hs hcard k _ hj (by omega)))
    · have e1 : C.surv δ g (C.steps h δ) (j + 1) k =
          C.hunt δ ∅ k (C.surv δ g (C.steps h δ) j k) (C.steps h δ (j + 1)) := by
        have : ¬ j + 1 < g k := by omega
        simp only [surv, grp, this, ite_false]
      rw [e1, EI_hunt_empty]
      exact ih (by omega) h1

end Rev

end Coal
