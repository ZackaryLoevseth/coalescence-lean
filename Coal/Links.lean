module

public import Coal.Updating

/-!
Birth-death updating on large graphs: on a connected graph with `N` vertices the mean number of steps
until one type is left is less than `(1 / 4 + 9 * N ^ (-1 / 3) + 9 * N ^ (-2 / 3)) * N ^ 4`.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Many short detours in parallel -/

/-- Two resistors in series. -/
theorem series {a b s t ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a⁻¹ + b⁻¹ ≤ ρ) :
    (s + t) ^ 2 ≤ ρ * (a * s ^ 2 + b * t ^ 2) := by
  have h1 : (s + t) ^ 2 ≤ (a⁻¹ + b⁻¹) * (a * s ^ 2 + b * t ^ 2) := by
    have e : (a⁻¹ + b⁻¹) * (a * s ^ 2 + b * t ^ 2) - (s + t) ^ 2 =
        (a * s - b * t) ^ 2 / (a * b) := by
      field_simp
      ring
    have : 0 ≤ (a * s - b * t) ^ 2 / (a * b) := by positivity
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- **Many short detours in parallel.**  If each place of `Z` is a detour from `u` to `w` of
resistance at most `ρ`, then the mean round trip between `u` and `w` is at most `ρ / #Z`. -/
theorem Rev.trip_common {C : Rev V} {m : V → V → ℝ} (hm : C.IsHit m) {u w : V} (huw : u ≠ w)
    (Z : Finset V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : u ∉ Z) (hw : w ∉ Z)
    (h1 : ∀ z ∈ Z, 0 < C.pi z * C.q z u) (h2 : ∀ z ∈ Z, 0 < C.pi z * C.q z w)
    (h : ∀ z ∈ Z, (C.pi z * C.q z u)⁻¹ + (C.pi z * C.q z w)⁻¹ ≤ ρ) :
    #Z * (m u w + m w u) ≤ ρ := by
  set f : V → ℝ := fun v => m v w - m v u with hf
  have h3 := C.two_mul_form f f
  rw [Rev.trip_energy hm u w] at h3
  set r := m u w + m w u with hr
  have hfr : f u - f w = r := by
    simp only [hf, hm.diag, hr]
    ring
  set c : V → V → ℝ := fun a b => C.pi a * C.q a b * ((f a - f b) * (f a - f b)) with hc
  have h0 : ∀ a b, 0 ≤ c a b := fun a b =>
    mul_nonneg (mul_nonneg (C.pi_pos a).le (C.q_nonneg a b)) (mul_self_nonneg _)
  have hsymm : ∀ a b, c a b = c b a := by
    intro a b
    simp only [hc]
    rw [C.rev a b]
    ring
  have h4 : ∑ z ∈ Z, (c z u + c z w) ≤ r := by
    have e1 : ∑ z ∈ Z, c u z ≤ ∑ b, c u b :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun b _ _ => h0 u b
    have e2 : ∑ z ∈ Z, c w z ≤ ∑ b, c w b :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun b _ _ => h0 w b
    have e3 : ∑ z ∈ Z, (c z u + c z w) ≤ ∑ z ∈ Z, ∑ b, c z b := by
      refine sum_le_sum fun z _ => ?_
      rw [← sum_pair (f := fun b => c z b) huw]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => h0 z b
    have e4 : ∑ a ∈ insert u (insert w Z), ∑ b, c a b ≤ ∑ a, ∑ b, c a b :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => sum_nonneg fun b _ => h0 a b
    rw [sum_insert (by simp [huw, hu]), sum_insert hw] at e4
    have e5 : ∑ z ∈ Z, (c z u + c z w) = ∑ z ∈ Z, c u z + ∑ z ∈ Z, c w z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun z _ => by rw [hsymm z u, hsymm z w]
    linarith
  have h5 : ∀ z ∈ Z, r ^ 2 ≤ ρ * (c z u + c z w) := by
    intro z hz
    have h6 := series (s := f u - f z) (t := f z - f w) (h1 z hz) (h2 z hz) (h z hz)
    have e : (f u - f z) + (f z - f w) = r := by
      rw [← hfr]
      ring
    rw [e] at h6
    refine h6.trans (le_of_eq ?_)
    simp only [hc]
    ring
  have h6 : #Z * r ^ 2 ≤ ρ * r := by
    calc (#Z : ℝ) * r ^ 2 = ∑ _z ∈ Z, r ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z, ρ * (c z u + c z w) := sum_le_sum h5
      _ = ρ * ∑ z ∈ Z, (c z u + c z w) := by rw [mul_sum]
      _ ≤ ρ * r := mul_le_mul_of_nonneg_left h4 hρ
  have hZ : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
  rcases le_or_gt r 0 with hr0 | hr0
  · exact (mul_nonpos_of_nonneg_of_nonpos hZ hr0).trans hρ
  · refine le_of_mul_le_mul_right ?_ hr0
    calc (#Z : ℝ) * r * r = #Z * r ^ 2 := by ring
      _ ≤ _ := h6

/-! ### Groups of consecutive places -/

/-- **Groups.**  Consecutive places with the relation `L` form groups.  One place with the largest
value of `e` in each group is enough to bound the products over the steps between groups. -/
theorem groups (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (L : ℕ → ℕ → Prop) [∀ i j, Decidable (L i j)]
    (l : ℕ) (hL : ∀ i j, i + 2 ≤ j → j ≤ l → ¬ L i j) :
    ∃ W : Finset ℕ, (∀ j ∈ W, j ≤ l) ∧ (∀ i ∈ W, ∀ j ∈ W, i < j → ¬ L i j) ∧
      ∑ i ∈ range l, (if L i (i + 1) then 0 else e i * e (i + 1)) ≤ (∑ i ∈ W, e i) ^ 2 / 4 := by
  have key : ∃ (W : Finset ℕ) (a : ℕ) (x y : ℝ), a ∈ W ∧ a ≤ l ∧ (∀ j ∈ W, j ≠ a → j < l) ∧
      (∀ i ∈ W, ∀ j ∈ W, i < j → ¬ L i j) ∧ e l ≤ e a ∧ e a ≤ x ∧ 0 ≤ y ∧ x + y = ∑ i ∈ W, e i ∧
      ∑ i ∈ range l, (if L i (i + 1) then 0 else e i * e (i + 1)) ≤ x * y := by
    induction l with
    | zero =>
      refine ⟨{0}, 0, e 0, 0, by simp, le_rfl, ?_, ?_, le_rfl, le_rfl, le_rfl, by simp, by simp⟩
      · intro j hj h
        exact absurd (mem_singleton.1 hj) h
      · intro i hi j hj h
        rw [mem_singleton.1 hi, mem_singleton.1 hj] at h
        exact absurd h (lt_irrefl _)
    | succ l ih =>
      obtain ⟨W, a, x, y, haW, hal, hW, hp, h1, h2, h3, h4, h5⟩ :=
        ih fun i j hij hj => hL i j hij (by omega)
      have hWl : ∀ j ∈ W, j ≤ l := by
        intro j hj
        by_cases h : j = a
        · rw [h]; exact hal
        · exact (hW j hj h).le
      have hnot : l + 1 ∉ W := fun h => by
        have := hWl _ h
        omega
      by_cases hl : L l (l + 1)
      · rcases le_or_gt (e (l + 1)) (e a) with h6 | h6
        · refine ⟨W, a, x, y, haW, by omega, fun j hj h => by have := hW j hj h; omega, hp, h6, h2,
            h3, h4, ?_⟩
          rw [sum_range_succ, ite_eq_left hl, add_zero]
          exact h5
        · refine ⟨insert (l + 1) (W.erase a), l + 1, x - e a + e (l + 1), y, mem_insert_self _ _,
            le_rfl, ?_, ?_, le_rfl, by linarith, h3, ?_, ?_⟩
          · intro j hj h
            have h7 := hWl j (mem_of_mem_erase ((mem_insert.1 hj).resolve_left h))
            omega
          · intro i hi j hj hij
            rcases mem_insert.1 hj with rfl | hj
            · rcases mem_insert.1 hi with rfl | hi
              · exact absurd hij (lt_irrefl _)
              · have h7 := hW i (mem_of_mem_erase hi) (ne_of_mem_erase hi)
                exact hL i (l + 1) (by omega) le_rfl
            · rcases mem_insert.1 hi with rfl | hi
              · have h7 := hWl j (mem_of_mem_erase hj)
                omega
              · exact hp i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
          · rw [sum_insert fun h => hnot (mem_of_mem_erase h)]
            have h7 := add_sum_erase W e haW
            linarith
          · rw [sum_range_succ, ite_eq_left hl, add_zero]
            exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) h3)
      · refine ⟨insert (l + 1) W, l + 1, y + e (l + 1), x, mem_insert_self _ _, le_rfl, ?_, ?_,
          le_rfl, by linarith, (he a).trans h2, ?_, ?_⟩
        · intro j hj h
          have h7 := hWl j ((mem_insert.1 hj).resolve_left h)
          omega
        · intro i hi j hj hij
          rcases mem_insert.1 hj with rfl | hj
          · rcases mem_insert.1 hi with rfl | hi
            · exact absurd hij (lt_irrefl _)
            · have h7 := hWl i hi
              rcases Nat.lt_or_ge i l with h8 | h8
              · exact hL i (l + 1) (by omega) le_rfl
              · rwa [show i = l by omega]
          · rcases mem_insert.1 hi with rfl | hi
            · have h7 := hWl j hj
              omega
            · exact hp i hi j hj hij
        · rw [sum_insert hnot]
          linarith
        · rw [sum_range_succ, ite_eq_right hl]
          have h7 := mul_le_mul_of_nonneg_right (h1.trans h2) (he (l + 1))
          linarith
  obtain ⟨W, a, x, y, haW, hal, hW, hp, h1, h2, h3, h4, h5⟩ := key
  refine ⟨W, fun j hj => ?_, hp, h5.trans ?_⟩
  · by_cases h : j = a
    · rw [h]; exact hal
    · exact (hW j hj h).le
  · rw [← h4]
    nlinarith [sq_nonneg (x - y)]

/-- **Sets that overlap little.**  Sets `A i` that meet only if their indices differ by at most two,
and then in at most `K` elements, have total size at most `N + 2 * K * #W`. -/
theorem sum_card_overlap (A : ℕ → Finset V) (W : Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ i ∈ W, ∀ j ∈ W, ∀ z, z ∈ A i → z ∈ A j → j ≤ i + 2)
    (h2 : ∀ i ∈ W, ∀ j ∈ W, i < j → (#{z ∈ A i | z ∈ A j} : ℝ) ≤ K) :
    ∑ i ∈ W, (#(A i) : ℝ) ≤ Fintype.card V + 2 * K * #W := by
  classical
  set P : ℕ → ℕ → Finset V := fun s i => {z ∈ A i | i + s ∈ W ∧ z ∈ A (i + s)} with hP
  have hPK : ∀ s, 0 < s → ∀ i ∈ W, (#(P s i) : ℝ) ≤ K := by
    intro s hs i hi
    by_cases h : i + s ∈ W
    · refine le_trans ?_ (h2 i hi (i + s) h (by omega))
      exact_mod_cast card_le_card (by
        intro z hz
        rw [hP, mem_filter] at hz
        exact mem_filter.2 ⟨hz.1, hz.2.2⟩)
    · have h3 : P s i = ∅ := by
        rw [hP]
        exact filter_eq_empty_iff.2 fun z _ h' => h h'.1
      rw [h3, card_empty, Nat.cast_zero]
      exact hK
  set B : ℕ → Finset V := fun i => A i \ (P 1 i ∪ P 2 i) with hB
  have h3 : ∀ i ∈ W, (#(A i) : ℝ) ≤ #(B i) + 2 * K := by
    intro i hi
    have h4 : #(A i) ≤ #(B i) + (#(P 1 i) + #(P 2 i)) := by
      have h5 : #(A i) ≤ #(B i) + #(P 1 i ∪ P 2 i) :=
        card_le_card_sdiff_add_card (s := A i) (t := P 1 i ∪ P 2 i)
      have h6 := card_union_le (P 1 i) (P 2 i)
      omega
    have h5 : (#(A i) : ℝ) ≤ #(B i) + (#(P 1 i) + #(P 2 i)) := by exact_mod_cast h4
    have h6 := hPK 1 one_pos i hi
    have h7 := hPK 2 two_pos i hi
    linarith
  have h4 : ∑ i ∈ W, #(B i) ≤ Fintype.card V := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · have key : ∀ i ∈ W, ∀ j ∈ W, i < j → Disjoint (B i) (B j) := by
        intro i hi j hj hij
        rw [disjoint_left]
        intro z hz hz'
        rw [hB, mem_sdiff, mem_union, not_or] at hz hz'
        have h5 := h1 i hi j hj z hz.1 hz'.1
        rcases (by omega : j = i + 1 ∨ j = i + 2) with rfl | rfl
        · exact hz.2.1 (mem_filter.2 ⟨hz.1, hj, hz'.1⟩)
        · exact hz.2.2 (mem_filter.2 ⟨hz.1, hj, hz'.1⟩)
      intro i hi j hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i hi j hj h
      · exact (key j hj i hi h).symm
  calc ∑ i ∈ W, (#(A i) : ℝ) ≤ ∑ i ∈ W, ((#(B i) : ℝ) + 2 * K) := sum_le_sum h3
    _ = (∑ i ∈ W, #(B i) : ℕ) + 2 * K * #W := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        have h5 : ((∑ i ∈ W, #(B i) : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast h4
        linarith

/-! ### Shortest routes with links -/

section Route

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of common neighbours. -/
def common (u w : V) : ℕ := #{z ∈ G.neighborFinset u | z ∈ G.neighborFinset w}

/-- The graph with an extra edge between any two vertices that have at least `K` common neighbours. -/
def linked (K : ℝ) : SimpleGraph V where
  Adj u w := u ≠ w ∧ (G.Adj u w ∨ K ≤ common G u w)
  symm := ⟨fun u w h => ⟨h.1.symm, h.2.imp (fun h => h.symm) fun h => by
    have e : common G w u = common G u w := by
      unfold common
      congr 1
      ext z
      simp only [mem_filter]
      exact and_comm
    rwa [e]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G}

theorem le_linked (K : ℝ) : G ≤ linked G K := fun _ _ h => ⟨h.ne, .inl h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Neighbours of one vertex on a shortest path are at distance at most two on it. -/
theorem near {H : SimpleGraph V} (hc : H.Connected) {x : V} {l : ℕ} {p : ℕ → V}
    (hp : ∀ i ≤ l, H.dist x (p i) = i) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) {z : V}
    (h : H.Adj (p i) z) (h' : H.Adj (p j) z) : j ≤ i + 2 := by
  have h1 := hc.dist_triangle (u := x) (v := p i) (w := z)
  have h2 := hc.dist_triangle (u := x) (v := z) (w := p j)
  rw [hp i hi, SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
  rw [hp j hj, SimpleGraph.dist_eq_one_iff_adj.2 h'.symm] at h2
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem not_adj_far {H : SimpleGraph V} (hc : H.Connected) {x : V} {l : ℕ} {p : ℕ → V}
    (hp : ∀ i ≤ l, H.dist x (p i) = i) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ l) :
    ¬ H.Adj (p i) (p j) := by
  intro h
  have h1 := hc.dist_triangle (u := x) (v := p i) (w := p j)
  rw [hp i (by omega), hp j hj, SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
  omega

/-- **A cheap route.**  Suppose that a distance `r` satisfies `r u w ≤ d u * d w` for neighbours and
`common u w * r u w ≤ N * (d u + d w)` for all `u ≠ w`.  Then `r` is at most
`N ^ 2 / 4 + 9 * N ^ (5 / 3) + 9 * N ^ (4 / 3)`. -/
theorem route (hc : G.Connected) {r : V → V → ℝ} {t : ℝ} (ht : 0 < t)
    (hN : (Fintype.card V : ℝ) = t ^ 3)
    (htri : ∀ (p : ℕ → V) (c : ℕ → ℝ) (l : ℕ), (∀ i < l, r (p i) (p (i + 1)) ≤ c i) →
      r (p 0) (p l) ≤ ∑ i ∈ range l, c i)
    (hadj : ∀ u w, G.Adj u w → r u w ≤ G.degree u * G.degree w)
    (hcom : ∀ u w, u ≠ w → common G u w * r u w ≤ t ^ 3 * (G.degree u + G.degree w)) (x y : V) :
    r x y ≤ t ^ 6 / 4 + 9 * t ^ 5 + 9 * t ^ 4 := by
  classical
  have hH : (linked G t).Connected := hc.mono (le_linked t)
  obtain ⟨p, hp0, hpl, hstep, hdist⟩ := exists_geodesic hH x ((linked G t).dist x y) y rfl
  generalize (linked G t).dist x y = l at *
  set d : ℕ → ℝ := fun i => G.degree (p i) with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => Nat.cast_nonneg _
  set e : ℕ → ℝ := fun i => if t ^ 2 ≤ d i then d i else 0 with he
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    simp only [he]
    split_ifs
    · exact hd0 i
    · exact le_rfl
  set L : ℕ → ℕ → Prop := fun i j => t ≤ common G (p i) (p j) with hL
  have hinj : ∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j := by
    intro i hi j hj hij
    rw [← hdist i hi, ← hdist j hj, hij]
  -- the degrees on the route
  have hsum : ∑ i ∈ range (l + 1), d i ≤ 3 * t ^ 3 := by
    have h1 : ∑ i ∈ range (l + 1), G.degree (p i) ≤ 3 * Fintype.card V := by
      rw [sum_degree_path]
      calc _ ≤ ∑ _z : V, 3 := by
            refine sum_le_sum fun z _ => ?_
            refine (card_le_card ?_).trans (card_adj_geodesic hH x l p hdist z)
            intro i hi
            rw [mem_filter] at hi ⊢
            exact ⟨hi.1, le_linked t hi.2⟩
        _ = 3 * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    rw [← hN]
    simp only [hd]
    exact_mod_cast h1
  have hsum1 : ∑ i ∈ range l, d i ≤ 3 * t ^ 3 := by
    refine le_trans ?_ hsum
    rw [sum_range_succ]
    linarith [hd0 l]
  have hsum2 : ∑ i ∈ range l, d (i + 1) ≤ 3 * t ^ 3 := by
    refine le_trans ?_ hsum
    rw [sum_range_succ']
    linarith [hd0 0]
  -- the cost of each step
  have hcost : ∀ i < l, r (p i) (p (i + 1)) ≤
      (if L i (i + 1) then 0 else e i * e (i + 1)) + t ^ 2 * (d i + d (i + 1)) := by
    intro i hi
    have h1 := hstep i hi
    have h2 : 0 ≤ t ^ 2 * (d i + d (i + 1)) :=
      mul_nonneg (by positivity) (add_nonneg (hd0 _) (hd0 _))
    by_cases h3 : L i (i + 1)
    · rw [ite_eq_left h3, zero_add]
      have h4 := hcom _ _ h1.1
      have h5 : 0 ≤ t ^ 2 * (d i + d (i + 1)) :=
        mul_nonneg (by positivity) (add_nonneg (hd0 _) (hd0 _))
      rcases le_or_gt (r (p i) (p (i + 1))) 0 with h6 | h6
      · exact h6.trans h2
      · have h7 : t * r (p i) (p (i + 1)) ≤ t * (t ^ 2 * (d i + d (i + 1))) := by
          calc _ ≤ common G (p i) (p (i + 1)) * r (p i) (p (i + 1)) :=
                mul_le_mul_of_nonneg_right h3 h6.le
            _ ≤ _ := h4
            _ = _ := by ring
        have h8 := le_of_mul_le_mul_left h7 ht
        linarith
    · rw [ite_eq_right h3]
      have h4 := hadj _ _ (h1.2.resolve_right h3)
      change _ ≤ d i * d (i + 1) at h4
      have h5 : 0 ≤ t ^ 2 * d i := mul_nonneg (by positivity) (hd0 _)
      have h6 : 0 ≤ t ^ 2 * d (i + 1) := mul_nonneg (by positivity) (hd0 _)
      by_cases h7 : t ^ 2 ≤ d i
      · by_cases h8 : t ^ 2 ≤ d (i + 1)
        · simp only [he]
          rw [ite_eq_left h7, ite_eq_left h8]
          linarith
        · have h9 := mul_nonneg (he0 i) (he0 (i + 1))
          have h10 := mul_le_mul_of_nonneg_left (not_le.1 h8).le (hd0 i)
          linarith
      · have h9 := mul_nonneg (he0 i) (he0 (i + 1))
        have h10 := mul_le_mul_of_nonneg_right (not_le.1 h7).le (hd0 (i + 1))
        linarith
  -- the groups
  obtain ⟨W, hWl, hWp, hWs⟩ := groups e he0 L l fun i j hij hj h =>
    not_adj_far hH hdist hij hj ⟨fun h' => by
      have := hinj i (by omega) j hj h'
      omega, .inr h⟩
  set W' := {i ∈ W | t ^ 2 ≤ d i} with hW'
  have h1 : ∑ i ∈ W, e i = ∑ i ∈ W', d i := by
    rw [hW', sum_filter]
  have h2 : ∑ i ∈ W', d i ≤ 3 * t ^ 3 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hd0 i) hsum
    exact mem_range.2 (Nat.lt_succ_of_le (hWl i (mem_filter.1 hi).1))
  have h3 : (#W' : ℝ) ≤ 3 * t := by
    have h4 : (#W' : ℝ) * t ^ 2 ≤ 3 * t * t ^ 2 := by
      calc (#W' : ℝ) * t ^ 2 = ∑ _i ∈ W', t ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ W', d i := sum_le_sum fun i hi => (mem_filter.1 hi).2
        _ ≤ 3 * t ^ 3 := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h4 : ∑ i ∈ W', d i ≤ t ^ 3 + 6 * t ^ 2 := by
    have h5 := sum_card_overlap (fun i => G.neighborFinset (p i)) W' ht.le
      (fun i hi j hj z hz hz' => near hH hdist (hWl i (mem_filter.1 hi).1)
        (hWl j (mem_filter.1 hj).1)
        (le_linked t ((SimpleGraph.mem_neighborFinset _ _ _).1 hz))
        (le_linked t ((SimpleGraph.mem_neighborFinset _ _ _).1 hz')))
      (fun i hi j hj hij => (not_le.1 (hWp i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij)).le)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at h5
    rw [hN] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * t)
    linarith
  have h5 : (∑ i ∈ W, e i) ^ 2 / 4 ≤ (t ^ 3 + 6 * t ^ 2) ^ 2 / 4 := by
    rw [h1]
    have := pow_le_pow_left₀ (sum_nonneg fun i _ => hd0 i) h4 2
    linarith
  have h6 := htri p _ l hcost
  rw [hp0, hpl, sum_add_distrib, ← mul_sum, sum_add_distrib] at h6
  have h7 := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity : 0 ≤ t ^ 2)
  calc r x y ≤ _ := h6
    _ ≤ (t ^ 3 + 6 * t ^ 2) ^ 2 / 4 + t ^ 2 * (3 * t ^ 3 + 3 * t ^ 3) :=
        add_le_add (hWs.trans h5) h7
    _ = _ := by ring

end Route

/-! ### The bound -/

variable {O : Type*} [MeasurableSpace O] [Fintype O] [DecidableEq O] [DiscreteMeasurableSpace O]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem (birth-death updating, large graphs).**  On a connected graph with `N ≥ 2` vertices,
from any types at the start, the mean number of steps until one type is left is less than
`(1 / 4 + 9 * N ^ (-1 / 3) + 9 * N ^ (-2 / 3)) * N ^ 4`. -/
theorem birthDeath_lt_quarter [Nontrivial V] (hc : G.Connected) (ξ : V → O) :
    meanSteps (birthDeath G) (Consensus V O) ξ <
      ENNReal.ofReal ((1 / 4 + 9 * (Fintype.card V : ℝ) ^ (-(1 / 3) : ℝ) +
        9 * (Fintype.card V : ℝ) ^ (-(2 / 3) : ℝ)) * (Fintype.card V : ℝ) ^ 4) := by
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
  set t : ℝ := N ^ (1 / 3 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num)
  have ht0 : 0 < t := by linarith
  have ht3 : N = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hcond : ∀ x y, G.Adj x y → C.pi x * C.q x y =
      (S * ((G.degree x : ℝ) * G.degree y))⁻¹ := by
    intro x y h
    have h4 : (0 : ℝ) < G.degree x := by exact_mod_cast hd _
    have h5 : (0 : ℝ) < G.degree y := by exact_mod_cast hd _
    change (G.degree x : ℝ)⁻¹ / S * (if G.Adj x y then (G.degree y : ℝ)⁻¹ else 0) = _
    rw [ite_eq_left h]
    field_simp
  have hT : ∀ x y, m x y + m y x ≤ N * (t ^ 6 / 4 + 9 * t ^ 5 + 9 * t ^ 4) := by
    intro x y
    have h1 := route hc (r := fun x y => (m x y + m y x) / S) ht0 ht3 (fun p c l h => by
        have h2 := Rev.trip_path hm hirr p (r := fun i => c i * S) (l := l) fun i hi =>
          (div_le_iff₀ hS0).1 (h i hi)
        rw [← sum_mul] at h2
        exact (div_le_iff₀ hS0).2 h2)
      (fun u w h => by
        have h2 := Rev.trip_edge hm u w
        have h4 : (0 : ℝ) < G.degree u := by exact_mod_cast hd _
        have h5 : (0 : ℝ) < G.degree w := by exact_mod_cast hd _
        rw [hcond u w h, inv_mul_le_iff₀ (by positivity), mul_one] at h2
        rw [div_le_iff₀ hS0]
        linarith)
      (fun u w huw => by
        have h2 := Rev.trip_common hm huw {z ∈ G.neighborFinset u | z ∈ G.neighborFinset w}
          (ρ := S * (t ^ 3 * (G.degree u + G.degree w))) (by positivity)
          (fun h => by simp at h) (fun h => by simp at h)
          (fun z hz => by
            rw [mem_filter, SimpleGraph.mem_neighborFinset] at hz
            exact mul_pos (C.pi_pos z) (hq _ _ hz.1.symm))
          (fun z hz => by
            rw [mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
            exact mul_pos (C.pi_pos z) (hq _ _ hz.2.symm))
          (fun z hz => by
            rw [mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
            rw [hcond _ _ hz.1.symm, hcond _ _ hz.2.symm, inv_inv, inv_inv, ← mul_add, ← mul_add]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hS0.le
            rw [← ht3, hN]
            exact_mod_cast (G.degree_lt_card_verts z).le)
        change (common G u w : ℝ) * ((m u w + m w u) / S) ≤ _
        rw [← mul_div_assoc, div_le_iff₀ hS0]
        calc _ ≤ _ := h2
          _ = _ := by ring) x y
    rw [div_le_iff₀ hS0] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hSN (by positivity)
  have h := steps_lt (birthDeath_eq hd) (bd_out hd) hm (hm.nonneg hirr) hT (by positivity) ξ
  refine h.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [← hN]
  have h1 : N ^ (-(1 / 3) : ℝ) = t⁻¹ := by
    rw [Real.rpow_neg (by linarith), ht]
  have h2 : N ^ (-(2 / 3) : ℝ) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [h1, h2]
  refine le_of_eq ?_
  rw [ht3]
  field_simp

end Coal
