import Coal.Graph

/-!
Voter models on graphs: the two rules, and the bounds for the mean number of steps until one type is
left.
-/

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] {O : Type*} [MeasurableSpace O]

/-! ### Statement -/

/-- **One step of death-birth updating**: a uniformly random vertex `v` takes the type of a uniformly
random neighbour `y`. -/
noncomputable def deathBirth (G : SimpleGraph V) [DecidableRel G.Adj] (ξ : V → O) :
    Measure (V → O) :=
  ∑ v, ∑ y ∈ G.neighborFinset v, ((Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree v : ℝ≥0∞)⁻¹) •
    Measure.dirac (update ξ v (ξ y))

/-- **One step of birth-death updating**: a uniformly random vertex `y` gives its type to a uniformly
random neighbour `v`. -/
noncomputable def birthDeath (G : SimpleGraph V) [DecidableRel G.Adj] (ξ : V → O) :
    Measure (V → O) :=
  ∑ y, ∑ v ∈ G.neighborFinset y, ((Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree y : ℝ≥0∞)⁻¹) •
    Measure.dirac (update ξ v (ξ y))

/-! ### From a reversible chain to steps -/

variable [Fintype O] [DecidableEq O] [DiscreteMeasurableSpace O]

omit [DecidableEq O] in
/-- If each of the `N` places acts at rate one on average, then the mean number of steps is `N` times
the mean time. -/
theorem steps_eq [Nonempty V] {C : Rev V} {κ : (V → O) → Measure (V → O)}
    (hκ : ∀ ξ, κ ξ = (Fintype.card V : ℝ≥0∞)⁻¹ • voterRate C ξ)
    (hout : ∑ v, C.out v = Fintype.card V) (ξ : V → O) :
    meanSteps κ (Consensus V O) ξ = Fintype.card V * consensusTime C ξ := by
  have hN : (Fintype.card V : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hN' : (Fintype.card V : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : ∀ ξ : V → O, (Fintype.card V : ℝ≥0∞)⁻¹ * voterRate C ξ Set.univ = 1 := by
    intro ξ
    rw [voterRate_univ, hout, ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel hN hN'
  have h2 : κ = unif (Fintype.card V : ℝ≥0∞)⁻¹ (voterRate C) := by
    funext ξ
    unfold unif
    rw [h1, tsub_self, zero_smul, zero_add, hκ]
  unfold consensusTime
  rw [meanHit_eq_unif (ENNReal.inv_ne_zero.2 hN') (ENNReal.inv_ne_top.2 hN) fun ξ => (h1 ξ).le,
    ← mul_assoc, ENNReal.mul_inv_cancel hN hN', one_mul, h2]

/-- The bound for the mean number of steps from a bound for all mean round trips. -/
theorem steps_lt [Nonempty V] {C : Rev V} {κ : (V → O) → Measure (V → O)}
    (hκ : ∀ ξ, κ ξ = (Fintype.card V : ℝ≥0∞)⁻¹ • voterRate C ξ)
    (hout : ∑ v, C.out v = Fintype.card V) {m : V → V → ℝ} {T : ℝ} (hm : C.IsHit m)
    (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T) (hT0 : 0 < T) (ξ : V → O) :
    meanSteps κ (Consensus V O) ξ < ENNReal.ofReal (Fintype.card V * T) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [steps_eq hκ hout, ← ENNReal.ofReal_natCast]
  have h1 := (consensusTime_le_of hm h0 hT hT0.le ξ).trans
    (ENNReal.ofReal_le_ofReal (Rev.total_le hm h0 hT hT0.le ξ))
  refine (mul_le_mul_right h1 _).trans_lt ?_
  rw [← ENNReal.ofReal_mul hN.le]
  refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hN hT0)).2 (mul_lt_mul_of_pos_left ?_ hN)
  have h2 : 0 < ∑ o, (∑ x with ξ x = o, C.pi x) ^ 3 := by
    obtain ⟨x⟩ := ‹Nonempty V›
    have h3 : ∀ o, 0 ≤ ∑ x with ξ x = o, C.pi x := fun o =>
      sum_nonneg fun x _ => (C.pi_pos x).le
    refine sum_pos' (fun o _ => pow_nonneg (h3 o) 3) ⟨ξ x, mem_univ _, pow_pos ?_ 3⟩
    exact sum_pos (fun x _ => C.pi_pos x) ⟨x, by simp⟩
  nlinarith

/-! ### The two chains -/

section Chains

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The simple random walk that jumps at rate one. -/
noncomputable def dbChain [Nonempty V] (hd : ∀ v, 0 < G.degree v) : Rev V where
  pi v := (G.degree v : ℝ) / ∑ w, (G.degree w : ℝ)
  q v y := if G.Adj v y then (G.degree v : ℝ)⁻¹ else 0
  pi_pos v := div_pos (by exact_mod_cast hd v)
    (sum_pos (fun w _ => by exact_mod_cast hd w) univ_nonempty)
  pi_sum := by
    rw [← sum_div]
    exact div_self (sum_pos (fun w _ => by exact_mod_cast hd w) univ_nonempty).ne'
  q_nonneg v y := by split_ifs <;> positivity
  rev v y := by
    have h1 : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hd v).ne'
    have h2 : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast (hd y).ne'
    by_cases h : G.Adj v y
    · rw [ite_eq_left h, ite_eq_left h.symm]
      field_simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero, mul_zero]

/-- The walk that jumps to each neighbour `y` at rate one over the degree of `y`. -/
noncomputable def bdChain [Nonempty V] (hd : ∀ v, 0 < G.degree v) : Rev V where
  pi v := (G.degree v : ℝ)⁻¹ / ∑ w, (G.degree w : ℝ)⁻¹
  q v y := if G.Adj v y then (G.degree y : ℝ)⁻¹ else 0
  pi_pos v := div_pos (inv_pos.2 (by exact_mod_cast hd v))
    (sum_pos (fun w _ => inv_pos.2 (by exact_mod_cast hd w)) univ_nonempty)
  pi_sum := by
    rw [← sum_div]
    exact div_self (sum_pos (fun w _ => inv_pos.2 (by exact_mod_cast hd w)) univ_nonempty).ne'
  q_nonneg v y := by split_ifs <;> positivity
  rev v y := by
    by_cases h : G.Adj v y
    · rw [ite_eq_left h, ite_eq_left h.symm]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero, mul_zero]

variable {G} [Nonempty V] (hd : ∀ v, 0 < G.degree v)

omit [DecidableEq V] [Nonempty V] in
theorem sum_adj_const (v : V) (c : ℝ) : ∑ y, (if G.Adj v y then c else 0) = G.degree v * c := by
  rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

omit [DecidableEq V] in
theorem db_out : ∑ v, (dbChain G hd).out v = Fintype.card V := by
  have h1 : ∀ v, (dbChain G hd).out v = 1 := by
    intro v
    have h2 : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hd v).ne'
    change ∑ y, (if G.Adj v y then (G.degree v : ℝ)⁻¹ else 0) = 1
    rw [sum_adj_const, mul_inv_cancel₀ h2]
  simp [h1]

omit [DecidableEq V] in
theorem bd_out : ∑ v, (bdChain G hd).out v = Fintype.card V := by
  have h1 : ∑ v, (bdChain G hd).out v = ∑ y, ∑ v, if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0 := by
    change ∑ v, ∑ y, (if G.Adj v y then (G.degree y : ℝ)⁻¹ else 0) = _
    rw [sum_comm]
    simp only [G.adj_comm]
  rw [h1]
  have h2 : ∀ y, ∑ v, (if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0) = 1 := by
    intro y
    have h2 : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast (hd y).ne'
    rw [sum_adj_const, mul_inv_cancel₀ h2]
  simp [h2]

omit [Fintype O] [DecidableEq O] [DiscreteMeasurableSpace O] in
theorem deathBirth_eq (ξ : V → O) : deathBirth G ξ =
    (Fintype.card V : ℝ≥0∞)⁻¹ • voterRate (dbChain G hd) ξ := by
  unfold deathBirth voterRate
  rw [smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [smul_sum, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have h2 : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
  change _ = _ • (ENNReal.ofReal (if G.Adj v y then (G.degree v : ℝ)⁻¹ else 0) • _)
  split_ifs
  · rw [ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_natCast, smul_smul]
  · simp

omit [Fintype O] [DecidableEq O] [DiscreteMeasurableSpace O] in
theorem birthDeath_eq (ξ : V → O) : birthDeath G ξ =
    (Fintype.card V : ℝ≥0∞)⁻¹ • voterRate (bdChain G hd) ξ := by
  unfold birthDeath voterRate
  rw [sum_comm (s := univ) (t := univ), smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_sum, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have h2 : (0 : ℝ) < G.degree y := by exact_mod_cast hd y
  change _ = _ • (ENNReal.ofReal (if G.Adj v y then (G.degree y : ℝ)⁻¹ else 0) • _)
  simp only [G.adj_comm v y]
  split_ifs
  · rw [ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_natCast, smul_smul]
  · simp

omit [DecidableEq V] [DecidableRel G.Adj] [Nonempty V] in
theorem irreducible_of {C : Rev V} (hc : G.Connected) (hq : ∀ x y, G.Adj x y → 0 < C.q x y) :
    C.Irreducible := by
  intro x y
  obtain ⟨p⟩ := hc.preconnected x y
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact .head (hq _ _ h) ih

end Chains

/-! ### The bounds -/

theorem amgm {N l : ℝ} (hl : 0 ≤ l) (hN : l ≤ N) : l * (N - l) ^ 2 ≤ 4 / 27 * N ^ 3 := by
  have h : 0 ≤ (N - 3 * l) ^ 2 * (4 * N - 3 * l) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem (death-birth updating).**  On a connected graph with `N ≥ 2` vertices, from any types at
the start, the mean number of steps until one type is left is less than
`(4 / 27) * N ^ 4 + 3 * N ^ 3`. -/
theorem deathBirth_lt [Nontrivial V] (hc : G.Connected) (ξ : V → O) :
    meanSteps (deathBirth G) (Consensus V O) ξ <
      ENNReal.ofReal (4 / 27 * (Fintype.card V : ℝ) ^ 4 + 3 * (Fintype.card V : ℝ) ^ 3) := by
  have hd : ∀ v, 0 < G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  set C := dbChain G hd with hC
  have hq : ∀ x y, G.Adj x y → 0 < C.q x y := by
    intro x y h
    change 0 < if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0
    rw [ite_eq_left h]
    exact inv_pos.2 (by exact_mod_cast hd x)
  have hirr := irreducible_of hc hq
  obtain ⟨m, hm⟩ := exists_isHit hirr
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hT : ∀ x y, m x y + m y x ≤ 4 / 27 * N ^ 3 + 3 * N ^ 2 := by
    intro x y
    obtain ⟨p, hp0, hpl, hadj, hdist⟩ := exists_geodesic hc x (G.dist x y) y rfl
    generalize G.dist x y = l at *
    set D : ℝ := ∑ w, (G.degree w : ℝ) with hD
    have hD0 : 0 < D := sum_pos (fun w _ => by exact_mod_cast hd w) univ_nonempty
    have h1 : ∀ i < l, m (p i) (p (i + 1)) + m (p (i + 1)) (p i) ≤ D := by
      intro i hi
      have h2 := Rev.trip_edge hm (p i) (p (i + 1))
      have h3 : C.pi (p i) * C.q (p i) (p (i + 1)) = D⁻¹ := by
        have h4 : (G.degree (p i) : ℝ) ≠ 0 := by exact_mod_cast (hd _).ne'
        change (G.degree (p i) : ℝ) / D * (if G.Adj (p i) (p (i + 1)) then (G.degree (p i) : ℝ)⁻¹
          else 0) = D⁻¹
        rw [ite_eq_left (hadj i hi)]
        field_simp
      rw [h3, inv_mul_le_iff₀ hD0, mul_one] at h2
      exact h2
    have h2 := Rev.trip_path hm hirr p h1
    rw [hp0, hpl, sum_const, card_range, nsmul_eq_mul] at h2
    refine h2.trans ?_
    obtain ⟨k, hk, hsum⟩ := sum_degree_le hc x l p hdist
    have h3 : D ≤ k * (k + 2) + 3 * k + 2 * (l + 1) := by
      rw [hD]
      exact_mod_cast hsum
    have h4 : (k : ℝ) = N - l - 1 := by
      have : (k : ℝ) + (l + 1) = N := by
        rw [hN]
        exact_mod_cast hk
      linarith
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h5 : D ≤ (N - l) ^ 2 + 3 * N := by
      rw [h4] at h3
      nlinarith
    have h6 := amgm hl0 (by linarith : (l : ℝ) ≤ N)
    have h7 := mul_le_mul_of_nonneg_left h5 hl0
    have h8 : (l : ℝ) * (3 * N) ≤ N * (3 * N) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc (l : ℝ) * D ≤ l * ((N - l) ^ 2 + 3 * N) := h7
      _ = l * (N - l) ^ 2 + l * (3 * N) := by ring
      _ ≤ 4 / 27 * N ^ 3 + N * (3 * N) := add_le_add h6 h8
      _ = _ := by ring
  have h := steps_lt (deathBirth_eq hd) (db_out hd) hm (hm.nonneg hirr) hT (by positivity) ξ
  refine h.trans_le (le_of_eq ?_)
  congr 1
  ring

/-- **Theorem (birth-death updating).**  On a connected graph with `N ≥ 2` vertices, from any types at
the start, the mean number of steps until one type is left is less than `(9 / 4) * N ^ 4`. -/
theorem birthDeath_lt [Nontrivial V] (hc : G.Connected) (ξ : V → O) :
    meanSteps (birthDeath G) (Consensus V O) ξ <
      ENNReal.ofReal (9 / 4 * (Fintype.card V : ℝ) ^ 4) := by
  have hd : ∀ v, 0 < G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  set C := bdChain G hd with hC
  have hq : ∀ x y, G.Adj x y → 0 < C.q x y := by
    intro x y h
    change 0 < if G.Adj x y then (G.degree y : ℝ)⁻¹ else 0
    rw [ite_eq_left h]
    exact inv_pos.2 (by exact_mod_cast hd y)
  have hirr := irreducible_of hc hq
  obtain ⟨m, hm⟩ := exists_isHit hirr
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  set S : ℝ := ∑ w, (G.degree w : ℝ)⁻¹ with hS
  have hS0 : 0 < S := sum_pos (fun w _ => inv_pos.2 (by exact_mod_cast hd w)) univ_nonempty
  have hSN : S ≤ N := by
    calc S ≤ ∑ _w : V, (1 : ℝ) := sum_le_sum fun w _ =>
          inv_le_one_of_one_le₀ (by exact_mod_cast hd w)
      _ = N := by simp [hN]
  have hT : ∀ x y, m x y + m y x ≤ 9 / 4 * N ^ 3 := by
    intro x y
    obtain ⟨p, hp0, hpl, hadj, hdist⟩ := exists_geodesic hc x (G.dist x y) y rfl
    generalize G.dist x y = l at *
    have h1 : ∀ i < l, m (p i) (p (i + 1)) + m (p (i + 1)) (p i) ≤
        S * ((G.degree (p i) : ℝ) * G.degree (p (i + 1))) := by
      intro i hi
      have h2 := Rev.trip_edge hm (p i) (p (i + 1))
      have h4 : (0 : ℝ) < G.degree (p i) := by exact_mod_cast hd _
      have h5 : (0 : ℝ) < G.degree (p (i + 1)) := by exact_mod_cast hd _
      have h3 : C.pi (p i) * C.q (p i) (p (i + 1)) =
          (S * ((G.degree (p i) : ℝ) * G.degree (p (i + 1))))⁻¹ := by
        change (G.degree (p i) : ℝ)⁻¹ / S * (if G.Adj (p i) (p (i + 1)) then
          (G.degree (p (i + 1)) : ℝ)⁻¹ else 0) = _
        rw [ite_eq_left (hadj i hi)]
        field_simp
      rw [h3, inv_mul_le_iff₀ (by positivity), mul_one] at h2
      exact h2
    have h2 := Rev.trip_path hm hirr p h1
    rw [hp0, hpl, ← mul_sum] at h2
    have h3 := sum_mul_succ_le (fun i => (G.degree (p i) : ℝ)) (fun i => Nat.cast_nonneg _) l
    have h4 : ∑ i ∈ range (l + 1), (G.degree (p i) : ℝ) ≤ 3 * N := by
      rw [hN]
      exact_mod_cast sum_degree_geodesic hc x l p hdist
    have h5 : 0 ≤ ∑ i ∈ range (l + 1), (G.degree (p i) : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
    have h6 : (∑ i ∈ range (l + 1), (G.degree (p i) : ℝ)) ^ 2 / 4 ≤ (3 * N) ^ 2 / 4 := by
      have := pow_le_pow_left₀ h5 h4 2
      linarith
    calc m x y + m y x ≤ S * ∑ i ∈ range l, (G.degree (p i) : ℝ) * G.degree (p (i + 1)) := h2
      _ ≤ S * ((3 * N) ^ 2 / 4) := mul_le_mul_of_nonneg_left (h3.trans h6) hS0.le
      _ ≤ N * ((3 * N) ^ 2 / 4) := mul_le_mul_of_nonneg_right hSN (by positivity)
      _ = _ := by ring
  have h := steps_lt (birthDeath_eq hd) (bd_out hd) hm (hm.nonneg hirr) hT (by positivity) ξ
  refine h.trans_le (le_of_eq ?_)
  congr 1
  ring

end Coal
