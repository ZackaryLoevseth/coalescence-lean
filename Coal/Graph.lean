module

public import Coal.Commute

/-!
Voter models on graphs.  In one step of death-birth updating a uniformly random vertex takes the type
of a uniformly random neighbour; in one step of birth-death updating a uniformly random vertex gives
its type to a uniformly random neighbour.  On a connected graph with `N` vertices the mean number of
steps until one type is left is less than `(4 / 27) * N ^ 4 + 3 * N ^ 3` for the first rule and less
than `(9 / 4) * N ^ 4` for the second.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Mean round trips as resistances -/

namespace Rev

variable {C : Rev V} {m : V → V → ℝ}

/-- The energy of the difference of two mean hitting times. -/
theorem trip_energy (hm : C.IsHit m) (x y : V) :
    C.E (fun v => (m v y - m v x) * C.L (fun v => m v y - m v x) v) = m x y + m y x := by
  have e : (fun v => (m v y - m v x) * C.L (fun v => m v y - m v x) v) = fun v =>
      (m v y - m v x) * C.L (fun v => m v y) v - (m v y - m v x) * C.L (fun v => m v x) v := by
    funext v
    have h1 := C.L_add (fun v => m v y) (fun v => (-1) * m v x) v
    rw [C.L_smul] at h1
    have h2 : (fun v => m v y - m v x) = fun v => m v y + (-1) * m v x := by
      funext v
      ring
    rw [h2, h1]
    ring
  rw [e, C.E_sub, hm.form_eq y fun v => m v y - m v x, hm.form_eq x fun v => m v y - m v x, hm.diag,
    hm.diag]
  ring

/-- A round trip along an edge: the mean time is at most one over the conductance. -/
theorem trip_edge (hm : C.IsHit m) (x y : V) : (C.pi x * C.q x y) * (m x y + m y x) ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [hm.diag]
    norm_num
  set c := C.pi x * C.q x y with hc
  have hc0 : 0 ≤ c := mul_nonneg (C.pi_pos x).le (C.q_nonneg x y)
  set f : V → ℝ := fun v => m v y - m v x with hf
  have h1 := C.two_mul_form f f
  rw [trip_energy hm x y] at h1
  set r := m x y + m y x with hr
  have hfr : f x - f y = r := by
    simp only [hf, hm.diag, hr]
    ring
  have h0 : ∀ a b, 0 ≤ C.pi a * C.q a b * ((f a - f b) * (f a - f b)) := fun a b =>
    mul_nonneg (mul_nonneg (C.pi_pos a).le (C.q_nonneg a b)) (mul_self_nonneg _)
  have h2 : 2 * (c * r ^ 2) ≤ ∑ a, ∑ b, C.pi a * C.q a b * ((f a - f b) * (f a - f b)) := by
    have e1 : c * r ^ 2 = C.pi x * C.q x y * ((f x - f y) * (f x - f y)) := by
      rw [hfr]
      ring
    have e2 : c * r ^ 2 = C.pi y * C.q y x * ((f y - f x) * (f y - f x)) := by
      rw [← C.rev x y, show f y - f x = -r by rw [← hfr]; ring]
      ring
    have h3 : c * r ^ 2 ≤ ∑ b, C.pi x * C.q x b * ((f x - f b) * (f x - f b)) := by
      rw [e1]
      exact single_le_sum (f := fun b => C.pi x * C.q x b * ((f x - f b) * (f x - f b)))
        (fun b _ => h0 x b) (mem_univ y)
    have h4 : c * r ^ 2 ≤ ∑ b, C.pi y * C.q y b * ((f y - f b) * (f y - f b)) := by
      rw [e2]
      exact single_le_sum (f := fun b => C.pi y * C.q y b * ((f y - f b) * (f y - f b)))
        (fun b _ => h0 y b) (mem_univ x)
    have h5 := sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ b, C.pi a * C.q a b *
      ((f a - f b) * (f a - f b))) (subset_univ ({x, y} : Finset V)) fun a _ _ =>
        sum_nonneg fun b _ => h0 a b
    rw [sum_pair hxy] at h5
    linarith
  have h3 : c * r ^ 2 ≤ r := by linarith
  rcases le_or_gt r 0 with hr0 | hr0
  · have := mul_nonneg hc0 (neg_nonneg.2 hr0)
    linarith
  · have h4 : (c * r) * r ≤ 1 * r := by
      calc _ = c * r ^ 2 := by ring
        _ ≤ _ := by rw [one_mul]; exact h3
    exact le_of_mul_le_mul_right h4 hr0

/-- The mean time from `x` to `z` is at most the mean time by way of `y`. -/
theorem hit_triangle (hm : C.IsHit m) (hC : C.Irreducible) (x y z : V) : m x z ≤ m x y + m y z := by
  have h1 := nonneg_of_L hC (g := fun v => (m v y + (-1) * m v z) + m y z) (z := y) (fun v hv => by
    have h2 := C.L_add (fun v => m v y + (-1) * m v z) (fun _ => m y z) v
    have h3 := C.L_add (fun v => m v y) (fun v => (-1) * m v z) v
    have h4 : C.L (fun _ => m y z) v = 0 := by simp [L]
    rw [h2, h3, h4, C.L_smul, hm.step v y hv, hm.L_eq]
    have := C.pi_pos z
    split_ifs
    · have : 0 < 1 / C.pi z := by positivity
      linarith
    · norm_num) (by rw [hm.diag]; linarith) x
  linarith

/-- A round trip along a path. -/
theorem trip_path (hm : C.IsHit m) (hC : C.Irreducible) (p : ℕ → V) {r : ℕ → ℝ} {l : ℕ}
    (h : ∀ i < l, m (p i) (p (i + 1)) + m (p (i + 1)) (p i) ≤ r i) :
    m (p 0) (p l) + m (p l) (p 0) ≤ ∑ i ∈ range l, r i := by
  induction l with
  | zero => simp [hm.diag]
  | succ l ih =>
    rw [sum_range_succ]
    have h1 := ih fun i hi => h i (hi.trans (Nat.lt_succ_self l))
    have h2 := h l (Nat.lt_succ_self l)
    have h3 := hit_triangle hm hC (p 0) (p l) (p (l + 1))
    have h4 := hit_triangle hm hC (p (l + 1)) (p l) (p 0)
    linarith

end Rev

/-! ### Shortest paths -/

section Paths

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_geodesic (hc : G.Connected) (x : V) (l : ℕ) (y : V) (hy : G.dist x y = l) :
    ∃ p : ℕ → V, p 0 = x ∧ p l = y ∧ (∀ i < l, G.Adj (p i) (p (i + 1))) ∧
      ∀ i ≤ l, G.dist x (p i) = i := by
  induction l generalizing y with
  | zero =>
    have h : x = y := hc.dist_eq_zero_iff.1 hy
    exact ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => by
      rw [Nat.le_zero.1 hi, SimpleGraph.dist_self]⟩
  | succ l ih =>
    obtain ⟨z, hz, hzy⟩ : ∃ z, G.dist x z = l ∧ G.Adj z y := by
      obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist y x
      rw [SimpleGraph.dist_comm, hy] at hq
      cases q with
      | nil => simp at hq
      | @cons _ z _ hyz q =>
        rw [SimpleGraph.Walk.length_cons] at hq
        refine ⟨z, le_antisymm ?_ ?_, hyz.symm⟩
        · rw [SimpleGraph.dist_comm]
          exact (SimpleGraph.dist_le q).trans (by omega)
        · have h1 := hc.dist_triangle (u := x) (v := z) (w := y)
          have h2 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hyz.symm
          omega
    obtain ⟨p, h1, h2, h3, h4⟩ := ih z hz
    refine ⟨fun i => if i ≤ l then p i else y, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only
      rw [ite_eq_left (Nat.zero_le l), h1]
    · dsimp only
      rw [ite_eq_right (by omega)]
    · dsimp only
      rcases Nat.lt_or_ge i l with h5 | h5
      · rw [ite_eq_left h5.le, ite_eq_left (by omega)]
        exact h3 i h5
      · have h6 : i = l := by omega
        rw [h6, ite_eq_left le_rfl, ite_eq_right (by omega), h2]
        exact hzy
    · dsimp only
      rcases Nat.lt_or_ge i (l + 1) with h5 | h5
      · rw [ite_eq_left (by omega)]
        exact h4 i (by omega)
      · have h6 : i = l + 1 := by omega
        rw [h6, ite_eq_right (by omega), hy]

omit [Fintype V] [DecidableEq V] in
/-- A vertex has at most three neighbours on a shortest path. -/
theorem card_adj_geodesic (hc : G.Connected) (x : V) (l : ℕ) (p : ℕ → V)
    (hp : ∀ i ≤ l, G.dist x (p i) = i) (z : V) : #{i ∈ range (l + 1) | G.Adj (p i) z} ≤ 3 := by
  have h2 : ({i ∈ range (l + 1) | G.Adj (p i) z} : Finset ℕ) ⊆
      Icc (G.dist x z - 1) (G.dist x z + 1) := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    have h3 := hp i (by omega)
    have h4 := hc.dist_triangle (u := x) (v := p i) (w := z)
    have h5 := hc.dist_triangle (u := x) (v := z) (w := p i)
    have h6 : G.dist (p i) z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2
    have h7 : G.dist z (p i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2.symm
    rw [mem_Icc]
    omega
  refine (card_le_card h2).trans ?_
  rw [Nat.card_Icc]
  omega

omit [Fintype V] [DecidableEq V] in
/-- A vertex of the path has at most two neighbours on it. -/
theorem card_adj_self (hc : G.Connected) (x : V) (l : ℕ) (p : ℕ → V)
    (hp : ∀ i ≤ l, G.dist x (p i) = i) {j : ℕ} (hj : j ≤ l) :
    #{i ∈ range (l + 1) | G.Adj (p i) (p j)} ≤ 2 := by
  have h2 : ({i ∈ range (l + 1) | G.Adj (p i) (p j)} : Finset ℕ) ⊆ {j - 1, j + 1} := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    have h3 := hp i (by omega)
    have h3' := hp j hj
    have h4 := hc.dist_triangle (u := x) (v := p i) (w := p j)
    have h5 := hc.dist_triangle (u := x) (v := p j) (w := p i)
    have h6 : G.dist (p i) (p j) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2
    have h7 : G.dist (p j) (p i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2.symm
    have h8 : i ≠ j := by
      rintro rfl
      exact G.loopless.irrefl _ hi.2
    rw [mem_insert, mem_singleton]
    omega
  exact (card_le_card h2).trans card_le_two

omit [DecidableEq V] in
theorem sum_degree_path (p : ℕ → V) (l : ℕ) : ∑ i ∈ range (l + 1), G.degree (p i) =
    ∑ z : V, #{i ∈ range (l + 1) | G.Adj (p i) z} := by
  calc ∑ i ∈ range (l + 1), G.degree (p i)
      = ∑ i ∈ range (l + 1), ∑ z : V, if G.Adj (p i) z then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← card_filter, ← SimpleGraph.neighborFinset_eq_filter,
          SimpleGraph.card_neighborFinset_eq_degree]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [card_filter]

omit [DecidableEq V] in
theorem sum_degree_geodesic (hc : G.Connected) (x : V) (l : ℕ) (p : ℕ → V)
    (hp : ∀ i ≤ l, G.dist x (p i) = i) :
    ∑ i ∈ range (l + 1), G.degree (p i) ≤ 3 * Fintype.card V := by
  rw [sum_degree_path]
  calc _ ≤ ∑ _z : V, 3 := sum_le_sum fun z _ => card_adj_geodesic hc x l p hp z
    _ = 3 * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **Few edges if there is a long shortest path.**  With `k` vertices off a shortest path with `l`
edges, the degrees add up to at most `k * (k + 2) + 3 * k + 2 * (l + 1)`. -/
theorem sum_degree_le (hc : G.Connected) (x : V) (l : ℕ) (p : ℕ → V)
    (hp : ∀ i ≤ l, G.dist x (p i) = i) : ∃ k : ℕ, k + (l + 1) = Fintype.card V ∧
      ∑ v, G.degree v ≤ k * (k + 2) + 3 * k + 2 * (l + 1) := by
  have hinj : Set.InjOn p (range (l + 1)) := by
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    rw [← hp i (by omega), ← hp j (by omega), hij]
  set P := (range (l + 1)).image p with hP
  have hcard : P.card = l + 1 := by rw [hP, card_image_of_injOn hinj, card_range]
  refine ⟨Pᶜ.card, by rw [← hcard, card_compl_add_card], ?_⟩
  set k := Pᶜ.card with hk
  -- vertices of the path
  have h1 : ∑ v ∈ P, G.degree v ≤ 2 * (l + 1) + 3 * k := by
    rw [hP, sum_image hinj, sum_degree_path, ← sum_add_sum_compl P]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _z ∈ P, 2 := by
            refine sum_le_sum fun z hz => ?_
            obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
            exact card_adj_self hc x l p hp (by rw [mem_range] at hj; omega)
        _ = _ := by rw [sum_const, hcard, smul_eq_mul, mul_comm]
    · calc _ ≤ ∑ _z ∈ Pᶜ, 3 := sum_le_sum fun z _ => card_adj_geodesic hc x l p hp z
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  -- the other vertices
  have h2 : ∑ v ∈ Pᶜ, G.degree v ≤ k * (k + 2) := by
    calc _ ≤ ∑ _v ∈ Pᶜ, (k + 2) := by
          refine sum_le_sum fun v hv => ?_
          have h3 : G.neighborFinset v ⊆
              Pᶜ.erase v ∪ ({i ∈ range (l + 1) | G.Adj (p i) v} : Finset ℕ).image p := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset] at hz
            by_cases h : z ∈ P
            · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
              exact mem_union_right _ (mem_image_of_mem p (mem_filter.2 ⟨hi, hz.symm⟩))
            · exact mem_union_left _ (mem_erase.2 ⟨hz.ne', mem_compl.2 h⟩)
          have h4 := (card_le_card h3).trans (card_union_le _ _)
          have h5 : (Pᶜ.erase v).card = k - 1 := card_erase_of_mem hv
          have h6 := (card_image_le (s := ({i ∈ range (l + 1) | G.Adj (p i) v} : Finset ℕ))
            (f := p)).trans (card_adj_geodesic hc x l p hp v)
          have h7 : 0 < k := card_pos.2 ⟨v, hv⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h4
          omega
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [← sum_add_sum_compl P]
  omega

end Paths

/-- The product of neighbouring terms. -/
theorem sum_mul_succ_le (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (l : ℕ) :
    ∑ i ∈ range l, a i * a (i + 1) ≤ (∑ i ∈ range (l + 1), a i) ^ 2 / 4 := by
  have key : ∃ x y : ℝ, 0 ≤ y ∧ a l ≤ x ∧ x + y = ∑ i ∈ range (l + 1), a i ∧
      ∑ i ∈ range l, a i * a (i + 1) ≤ x * y := by
    induction l with
    | zero => exact ⟨a 0, 0, le_rfl, le_rfl, by simp, by simp⟩
    | succ l ih =>
      obtain ⟨x, y, hy, hx, hs, hp⟩ := ih
      refine ⟨y + a (l + 1), x, (ha l).trans hx, by linarith, ?_, ?_⟩
      · rw [sum_range_succ, ← hs]
        ring
      · rw [sum_range_succ]
        have := mul_le_mul_of_nonneg_right hx (ha (l + 1))
        linarith
  obtain ⟨x, y, -, -, hs, hp⟩ := key
  rw [← hs]
  nlinarith [sq_nonneg (x - y)]

end Coal
