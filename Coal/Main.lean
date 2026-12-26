module

public import Coal.Groups

/-!
Assembly.  For a finite reversible chain the mean time until merging walkers, started from any set of
places, have become one walker is at most `50` times Kemeny's constant.  Here both times are given
by first-step equations; `Coal/Theorem.lean` states the result for the random processes themselves.
-/

@[expose] public section

open Finset Function Filter Topology

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Rev V} {h : V → ℝ} {δ : ℝ}

/-! ### Independent walkers occupy every place -/

theorem EI_avoid {I : Type*} [Fintype I] [DecidableEq I] (C : Rev V) (v : V) :
    C.EI (fun x : I → V => if ∀ i, x i ≠ v then 1 else 0) = (1 - C.pi v) ^ Fintype.card I := by
  have h1 := Finset.prod_univ_sum (fun _ : I => (univ : Finset V))
    fun _ y => C.pi y * if y ≠ v then 1 else 0
  have h2 : ∑ y, C.pi y * (if y ≠ v then (1 : ℝ) else 0) = 1 - C.pi v := by
    have h3 : ∀ y, C.pi y * (if y ≠ v then (1 : ℝ) else 0) = C.pi y - if y = v then C.pi y else 0 := by
      intro y
      by_cases hy : y = v <;> simp [hy]
    simp only [h3, sum_sub_distrib, C.pi_sum, sum_ite_eq', mem_univ, ite_true]
  simp only [h2, prod_const, card_univ, Fintype.piFinset_univ] at h1
  rw [h1]
  unfold EI
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  congr 1
  beta_reduce
  split_ifs with hx
  · exact (prod_eq_one fun i _ => ite_eq_left (hx i)).symm
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem EI_cover {I : Type*} [Fintype I] [DecidableEq I] (C : Rev V) :
    1 - ∑ v, (1 - C.pi v) ^ Fintype.card I ≤
      C.EI (fun x : I → V => if (univ : Finset I).image x = univ then 1 else 0) := by
  have h1 : C.EI (fun x : I → V => 1 - ∑ v, if ∀ i, x i ≠ v then 1 else 0) =
      1 - ∑ v, (1 - C.pi v) ^ Fintype.card I := by
    rw [C.EI_sub, C.EI_const, C.EI_sum]
    simp only [EI_avoid]
  rw [← h1]
  refine C.EI_mono fun x => ?_
  have h0 : ∀ v, (0 : ℝ) ≤ if ∀ i, x i ≠ v then 1 else 0 := fun v => by split_ifs <;> norm_num
  split_ifs with hx
  · have := sum_nonneg fun v (_ : v ∈ univ) => h0 v
    linarith
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ (univ : Finset I).image x := by
      by_contra hne
      push Not at hne
      exact hx (eq_univ_iff_forall.2 hne)
    have h2 : ∀ i, x i ≠ v := fun i hi => hv (mem_image.2 ⟨i, mem_univ _, hi⟩)
    have h3 := single_le_sum (fun v _ => h0 v) (mem_univ v)
    rw [ite_eq_left h2] at h3
    linarith

omit [DecidableEq V] in
theorem pi_le_one (C : Rev V) (v : V) : C.pi v ≤ 1 := by
  rw [← C.pi_sum]
  exact single_le_sum (fun x _ => (C.pi_pos x).le) (mem_univ v)

theorem exists_cover (C : Rev V) : ∃ J : ℕ, ∀ n, J ≤ n → ∑ v, (1 - C.pi v) ^ n ≤ 1 / 10 := by
  have h1 : Tendsto (fun n : ℕ => ∑ v, (1 - C.pi v) ^ n) atTop (𝓝 (∑ _v : V, 0)) :=
    tendsto_finsetSum _ fun v _ => tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [C.pi_le_one v]) (by linarith [C.pi_pos v])
  rw [sum_const_zero] at h1
  exact eventually_atTop.1 (h1.eventually (ge_mem_nhds (by norm_num)))

/-! ### The labels -/

/-- The labels of the walkers: `hunters j` of them in group `j`, for `j = 0, …, J + 1`. -/
abbrev Lab (C : Rev V) (h : V → ℝ) (J : ℕ) : Type := Σ j : Fin (J + 2), Fin (C.hunters h j)

/-- The group of a label. -/
def labGrp {J : ℕ} (i : C.Lab h J) : ℕ := i.1

omit [DecidableEq V] in
theorem lab_zero {J : ℕ} (i k : C.Lab h J) (hi : labGrp i = 0) (hk : labGrp k = 0) : i = k := by
  obtain ⟨⟨i, hi'⟩, a⟩ := i
  obtain ⟨⟨k, hk'⟩, b⟩ := k
  simp only [labGrp] at hi hk
  subst hi hk
  have : a = b := by
    have ha := a.2
    have hb := b.2
    simp only [hunters] at ha hb
    exact Fin.ext (by omega)
  rw [this]

theorem lab_card {J : ℕ} (j : ℕ) (hj : j < J + 2) :
    (univ.filter fun i : C.Lab h J => labGrp i = j).card = C.hunters h j := by
  have h1 : (univ.filter fun i : C.Lab h J => labGrp i = j) =
      (univ : Finset (Fin (C.hunters h j))).map
        (Function.Embedding.sigmaMk (β := fun j : Fin (J + 2) => Fin (C.hunters h j)) ⟨j, hj⟩) := by
    ext ⟨⟨i, hi⟩, a⟩
    constructor
    · intro hm
      have h2 : i = j := (mem_filter.1 hm).2
      subst h2
      exact Finset.mem_map.2 ⟨a, mem_univ _, rfl⟩
    · intro hm
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hm
      have h2 := congrArg (fun p => (p.1 : ℕ)) hb
      exact mem_filter.2 ⟨mem_univ _, h2.symm⟩
  rw [h1, card_map, card_univ, Fintype.card_fin]

theorem Good.lab_le (hg : C.Good h) (J : ℕ) : J + 2 ≤ Fintype.card (C.Lab h J) := by
  have h1 : ∀ j : Fin (J + 2), 1 ≤ C.hunters h j := by
    rintro ⟨j, hj⟩
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have := hg.two_le_hunters j
      have h2 : 2 ≤ C.hunters h (j + 1) := by exact_mod_cast this
      change 1 ≤ C.hunters h (j + 1)
      omega
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (J + 2)))) => h1 j
  simpa using h2

/-! ### More than one walker is left with small probability -/

theorem Good.left_le [Nonempty V] (hg : C.Good h) {J : ℕ} {O : ℝ} (ht : C.Tiny δ (C.Lab h J) O)
    (hs : C.Small h δ J) (hJ : ∑ v, (1 - C.pi v) ^ Fintype.card (C.Lab h J) ≤ 1 / 10) :
    C.left δ (∑ j ∈ range (J + 1), C.steps h δ j) univ ≤ 13827 / 182500 := by
  set N := ∑ j ∈ range (J + 1), C.steps h δ j with hN
  have h1 : ∀ x : C.Lab h J → V, C.left δ N (univ.image x) ≤
      ∑ k with 0 < labGrp k, C.surv δ labGrp (C.steps h δ) J k x := fun x =>
    left_le_surv ht (g := labGrp) (fun i k hi hk => lab_zero i k hi hk) (C.steps h δ) J univ
      (fun i _ => mem_univ i) x
  have h2 : C.EI (fun x : C.Lab h J → V => C.left δ N (univ.image x)) ≤ 12444 / 182500 := by
    refine (C.EI_mono h1).trans ?_
    rw [C.EI_sum]
    refine le_trans ?_ (hg.survivors_le hs)
    have h3 : ∀ k ∈ (univ : Finset (C.Lab h J)).filter (fun k => 0 < labGrp k),
        C.EI (C.surv δ labGrp (C.steps h δ) J k) ≤ C.E (C.u h δ (labGrp k - 1)) := by
      intro k hk
      have hk0 : 0 < labGrp k := (mem_filter.1 hk).2
      have hk1 : labGrp k < J + 2 := k.1.2
      exact hg.EI_surv_le ht hs (fun j hj => lab_card j (by omega)) k (labGrp k - 1) (by omega) J le_rfl
        (by omega)
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_filter, Fintype.sum_sigma, Fin.sum_univ_succ]
    have h4 : ∑ a : Fin (C.hunters h ((0 : Fin (J + 2)) : ℕ)),
        (if 0 < labGrp ⟨0, a⟩ then C.E (C.u h δ (labGrp ⟨0, a⟩ - 1)) else 0) = 0 :=
      sum_eq_zero fun a _ => ite_eq_right (by simp [labGrp])
    rw [h4, zero_add, sum_range]
    refine sum_congr rfl fun j _ => ?_
    have h5 : ∀ a : Fin (C.hunters h (j.succ : ℕ)),
        (if 0 < labGrp ⟨j.succ, a⟩ then C.E (C.u h δ (labGrp ⟨j.succ, a⟩ - 1)) else 0) = C.E (C.u h δ j) := by
      intro a
      have e : labGrp ⟨j.succ, a⟩ = j + 1 := Fin.val_succ j
      rw [e, ite_eq_left (Nat.succ_pos _), Nat.add_sub_cancel]
    simp only [h5, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.val_succ]
  have h3 : C.left δ N univ * C.EI (fun x : C.Lab h J → V =>
      if (univ : Finset (C.Lab h J)).image x = univ then 1 else 0) ≤ 12444 / 182500 := by
    rw [← C.EI_smul]
    refine (C.EI_mono fun x => ?_).trans h2
    split_ifs with hx
    · rw [hx, mul_one]
    · rw [mul_zero]
      exact left_nonneg ht.pos.le ht.sites _ _
  have h4 := EI_cover (I := C.Lab h J) C
  have h5 := left_nonneg (C := C) ht.pos.le ht.sites N univ
  have h6 := mul_le_mul_of_nonneg_left (le_trans (by linarith : (9 : ℝ) / 10 ≤ _) h4) h5
  linarith

/-! ### From the tail to the mean -/

/-- `τ A` satisfies the first-step inequalities for the mean time until merging walkers started from
the places `A` have become one walker: it is `0` for at most one walker, and otherwise it decreases
at rate at most one. -/
structure SubCoal (C : Rev V) (τ : Finset V → ℝ) : Prop where
  zero : ∀ A, A.card ≤ 1 → τ A = 0
  step : ∀ A, 1 < A.card → ∑ v ∈ A, ∑ y, C.q v y * (τ A - τ (mv v y A)) ≤ 1

omit [Fintype V] in
theorem card_mv_le (v y : V) (A : Finset V) : (mv v y A).card ≤ A.card := card_image_le

theorem SubCoal.le_T {τ : Finset V → ℝ} (hτ : C.SubCoal τ) (hδ : 0 ≤ δ) (A : Finset V) :
    τ A ≤ C.T δ τ A + δ * many A := by
  unfold T many
  split_ifs with hA
  · have h1 : ∑ v, ∑ y, C.q v y * (τ (mv v y A) - τ A) =
        ∑ v ∈ A, ∑ y, C.q v y * (τ (mv v y A) - τ A) := by
      refine (sum_subset (subset_univ A) fun v _ hv => ?_).symm
      refine sum_eq_zero fun y _ => ?_
      rw [mv_of_notMem hv, sub_self, mul_zero]
    have h2 : ∑ v ∈ A, ∑ y, C.q v y * (τ (mv v y A) - τ A) =
        -∑ v ∈ A, ∑ y, C.q v y * (τ A - τ (mv v y A)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by ring
    have h3 := mul_le_mul_of_nonneg_left (hτ.step A hA) hδ
    rw [h1, h2]
    linarith
  · have h1 : ∀ v y, τ (mv v y A) = 0 := fun v y =>
      hτ.zero _ ((card_mv_le v y A).trans (not_lt.1 hA))
    simp [h1, hτ.zero A (not_lt.1 hA)]

theorem SubCoal.le_left {τ : Finset V → ℝ} (hτ : C.SubCoal τ) (hδ : 0 ≤ δ)
    (hs : δ * ∑ v, C.out v ≤ 1) {B : ℝ} (hB : ∀ A, τ A ≤ B * many A) (n : ℕ) (A : Finset V) :
    τ A ≤ δ * n + B * C.left δ n A := by
  induction n generalizing A with
  | zero =>
    have := hB A
    simpa [left] using this
  | succ n ih =>
    have h1 := hτ.le_T hδ A
    have h2 := T_mono (C := C) hδ hs (f := τ) (g := fun A => δ * n + B * C.left δ n A) (A := A)
      (B := A) (ih A) fun v y => ih _
    have h3 : C.T δ (fun A => δ * n + B * C.left δ n A) A = δ * n + B * C.left δ (n + 1) A := by
      have e : ∑ v, ∑ y, C.q v y *
          (δ * n + B * C.left δ n (mv v y A) - (δ * n + B * C.left δ n A)) =
          B * ∑ v, ∑ y, C.q v y * (C.left δ n (mv v y A) - C.left δ n A) := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      change _ = δ * n + B * C.T δ (C.left δ n) A
      unfold T
      rw [e]
      ring
    have h4 : δ * many A ≤ δ := by
      refine mul_le_of_le_one_right hδ ?_
      unfold many
      split_ifs <;> norm_num
    rw [h3] at h2
    push_cast
    linarith

/-- The case in which Kemeny's constant is `1`. -/
theorem Good.coal_le (hg : C.Good h) {τ : Finset V → ℝ} (hτ : C.SubCoal τ) (A : Finset V) :
    τ A ≤ 50 := by
  have hV : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := C.pi_sum
    rw [univ_eq_empty, sum_empty] at this
    norm_num at this
  obtain ⟨J, hJ⟩ := C.exists_cover
  have hcov := hJ (Fintype.card (C.Lab h J)) (by have := hg.lab_le J; omega)
  -- a step length that is small enough
  set O := ∑ v, C.out v with hO
  have hO1 : ∀ x, C.out x ≤ O := fun x =>
    single_le_sum (fun x _ => out_nonneg (C := C) x) (mem_univ x)
  have hO0 : 0 ≤ O := sum_nonneg fun x _ => out_nonneg x
  set c : ℝ := ((Fintype.card (C.Lab h J) : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set B : ℝ := ∑ j ∈ range (J + 1), (C.hunters h j : ℝ) with hBdef
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set Z : ℝ := 1 + O * (1 + 2 * c) + O + B + 4 * (J + 1) with hZ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hOc : 0 ≤ O * (1 + 2 * c) := by positivity
  have hZ0 : 0 < Z := by positivity
  set δ : ℝ := 1 / Z with hδdef
  have hδ : 0 < δ := by positivity
  have hle : ∀ t, t ≤ Z → δ * t ≤ 1 := fun t ht => by
    rw [hδdef, one_div, inv_mul_le_iff₀ hZ0, mul_one]
    exact ht
  have ht : C.Tiny δ (C.Lab h J) O := ⟨hδ, hO1, hle _ (by rw [hZ]; linarith), hle _ (by
    rw [hZ]; linarith)⟩
  have hs : C.Small h δ J := by
    refine ⟨hδ, fun j hj x => hle _ ?_⟩
    have h1 : (C.hunters h j : ℝ) ≤ B :=
      single_le_sum (f := fun j => (C.hunters h j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_range.2 (by omega))
    have h2 := hO1 x
    rw [hZ]
    linarith
  have h1 := hg.left_le ht hs hcov
  have h2 := hg.time_le hδ J
  have h3 : (J + 1) * δ ≤ 1 / 4 := by
    have := hle (4 * (J + 1)) (by rw [hZ]; linarith)
    linarith
  -- the largest mean time
  obtain ⟨A₀, -, hA₀⟩ := exists_max_image (univ : Finset (Finset V)) τ ⟨∅, mem_univ _⟩
  have h4 : 0 ≤ τ A₀ := by
    have := hA₀ ∅ (mem_univ _)
    rwa [hτ.zero ∅ (by simp)] at this
  have h5 : ∀ A, τ A ≤ τ A₀ * many A := by
    intro A
    unfold many
    split_ifs with hA
    · rw [mul_one]
      exact hA₀ A (mem_univ _)
    · rw [hτ.zero A (not_lt.1 hA), mul_zero]
  have h6 := hτ.le_left hδ.le ht.sites h5 (∑ j ∈ range (J + 1), C.steps h δ j) A₀
  have h7 := left_mono (C := C) hδ.le ht.sites (∑ j ∈ range (J + 1), C.steps h δ j)
    (subset_univ A₀)
  have h8 := mul_le_mul_of_nonneg_left (h7.trans h1) h4
  push_cast at h6
  have h9 := hA₀ A (mem_univ _)
  linarith

/-! ### Any time scale -/

/-- The same chain with all rates multiplied by `c`. -/
noncomputable def scale (C : Rev V) (c : ℝ) (hc : 0 < c) : Rev V where
  pi := C.pi
  q x y := c * C.q x y
  pi_pos := C.pi_pos
  pi_sum := C.pi_sum
  q_nonneg x y := mul_nonneg hc.le (C.q_nonneg x y)
  rev x y := by
    have := C.rev x y
    linear_combination c * this

theorem IsHit.subsingleton {m : V → V → ℝ} (hm : C.IsHit m) (hK : C.kemeny m = 0) :
    Subsingleton V := by
  have h1 : ∀ z, C.far m z = 0 := by
    have h2 := hm.E_far
    rw [hK] at h2
    have h3 := (sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg (C.pi_pos z).le (hm.far_nonneg z)).1 h2
    intro z
    have h4 := h3 z (mem_univ z)
    exact (mul_eq_zero.1 h4).resolve_left (C.pi_pos z).ne'
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have h2 : ∀ z, (if z = x then (1 : ℝ) else 0) = C.E fun z => if z = x then 1 else 0 := by
    intro z
    have h3 := hm.eval z fun z => if z = x then 1 else 0
    rw [h1, zero_mul] at h3
    have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  have h3 := h2 x
  have h4 := h2 y
  rw [← h3] at h4
  simp [Ne.symm hxy] at h4

/-- **Coalescence and Kemeny's constant.**  For a finite reversible chain, the mean time until
merging walkers, started from any set of places, have become one walker is at most `50` times the
mean time to go from a random place to an independent random place. -/
theorem coalescence_le {m : V → V → ℝ} (hm : C.IsHit m) {τ : Finset V → ℝ} (hτ : C.SubCoal τ)
    (A : Finset V) : τ A ≤ 50 * C.kemeny m := by
  have hK0 : 0 ≤ C.kemeny m := by
    rw [← hm.E_far]
    exact C.E_nonneg hm.far_nonneg
  rcases hK0.eq_or_lt with hK | hK
  · have := hm.subsingleton hK.symm
    rw [← hK, mul_zero, hτ.zero A (card_le_one_of_subsingleton A)]
  · set K := C.kemeny m with hKdef
    have hm' : (C.scale K hK).IsHit fun x z => m x z / K := by
      refine ⟨fun z => by rw [hm.diag, zero_div], fun x z hxz => ?_⟩
      have h1 := hm.step x z hxz
      unfold L at h1 ⊢
      rw [← h1]
      refine sum_congr rfl fun y _ => ?_
      change K * C.q x y * (m x z / K - m y z / K) = _
      field_simp
    have hK' : (C.scale K hK).kemeny (fun x z => m x z / K) = 1 := by
      have h1 : (C.scale K hK).kemeny (fun x z => m x z / K) = C.kemeny m / K := by
        unfold kemeny
        rw [sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun z _ => ?_
        change C.pi x * C.pi z * (m x z / K) = _
        ring
      rw [h1, ← hKdef, div_self hK.ne']
    have hτ' : (C.scale K hK).SubCoal fun A => τ A / K := by
      refine ⟨fun A hA => by rw [hτ.zero A hA, zero_div], fun A hA => ?_⟩
      refine le_trans (le_of_eq ?_) (hτ.step A hA)
      refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
      change K * C.q v y * (τ A / K - τ (mv v y A) / K) = _
      field_simp
    have h1 := (hm'.good hK').coal_le hτ' A
    rwa [div_le_iff₀ hK] at h1

end Rev

end Coal
