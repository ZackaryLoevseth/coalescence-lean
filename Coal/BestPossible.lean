module

public import Coal.Lower
public import Coal.Meeting

/-!
**The constants in the bounds for first meetings.**

* On two states the constant `1` of Proposition 4.3 is reached in the limit, and the mean meeting
  time of two walks in different states is Kemeny's constant.
* On the complete graph with `n` vertices the two sides of Proposition 4.2 become equal as `n`
  grows, for every number of walks.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped ENNReal

namespace Coal

/-! ### Two states -/

/-- The chain on two states with the reversible law `(1 - p, p)`.  It jumps to the other state at a
rate equal to the mass of that state. -/
noncomputable def twoStates (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : Rev (Fin 2) where
  pi := ![1 - p, p]
  q x y := if x = y then 0 else ![1 - p, p] y
  pi_pos x := by
    fin_cases x
    · exact sub_pos.2 h1
    · exact h0
  pi_sum := by simp
  q_nonneg x y := by
    fin_cases x <;> fin_cases y <;> simp [h0.le, h1.le]
  rev x y := by
    fin_cases x <;> fin_cases y <;> simp [mul_comm]

section TwoStates

variable {p : ℝ} {h0 : 0 < p} {h1 : p < 1}

theorem twoStates_L_zero (f : Fin 2 → ℝ) : (twoStates p h0 h1).L f 0 = p * (f 0 - f 1) := by
  unfold Rev.L
  rw [Fin.sum_univ_two]
  simp [twoStates]

theorem twoStates_L_one (f : Fin 2 → ℝ) : (twoStates p h0 h1).L f 1 = (1 - p) * (f 1 - f 0) := by
  unfold Rev.L
  rw [Fin.sum_univ_two]
  simp [twoStates]

theorem twoStates_isHit : (twoStates p h0 h1).IsHit fun x z =>
    if x = z then 0 else (![1 - p, p] z)⁻¹ := by
  have h2 : 1 - p ≠ 0 := (sub_pos.2 h1).ne'
  refine ⟨fun z => by simp, fun x z hxz => ?_⟩
  fin_cases x <;> fin_cases z
  · exact absurd rfl hxz
  · change (twoStates p h0 h1).L _ 0 = 1
    rw [twoStates_L_zero]
    simp [h0.ne']
  · change (twoStates p h0 h1).L _ 1 = 1
    rw [twoStates_L_one]
    simp [h2]
  · exact absurd rfl hxz

theorem twoStates_irreducible : (twoStates p h0 h1).Irreducible := by
  intro x y
  by_cases h : x = y
  · rw [h]
  · refine .single ?_
    fin_cases x <;> fin_cases y
    · exact absurd rfl h
    · simpa [twoStates] using h0
    · simpa [twoStates] using h1
    · exact absurd rfl h

theorem twoStates_kemenyTime : kemenyTime (twoStates p h0 h1) = 1 := by
  rw [kemenyTime_eq_ofReal twoStates_isHit twoStates_irreducible,
    ← twoStates_isHit.kemeny_eq (0 : Fin 2), Fin.sum_univ_two]
  simp [twoStates, h0.ne']

/-- Two walks in different states meet at the first jump of either. -/
theorem twoStates_meetTime : meetTime (twoStates p h0 h1) ![0, 1] = 1 := by
  have h2 := isFirst (ι := Fin 2) (twoStates_irreducible (p := p) (h0 := h0) (h1 := h1)) (by simp)
  have h3 := h2.step ![0, 1] fun h => absurd (met_pair.1 h) (by decide)
  have e0 : ∀ a : Fin 2, update ![(0 : Fin 2), 1] 0 a = ![a, 1] := by decide
  have e1 : ∀ b : Fin 2, update ![(0 : Fin 2), 1] 1 b = ![0, b] := by decide
  rw [Fin.sum_univ_two] at h3
  unfold Rev.PL at h3
  simp only [e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  rw [twoStates_L_zero, twoStates_L_one, h2.met _ (met_pair.2 rfl), h2.met _ (met_pair.2 rfl)] at h3
  have h4 : (meetTime (twoStates p h0 h1) ![0, 1]).toReal = 1 := by linarith
  rwa [← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff' ?_ ENNReal.one_ne_top] at h4
  intro h
  rw [h] at h4
  simp at h4

/-- One walk stands in the first state, the other one starts from the reversible law. -/
theorem twoStates_oneSided : ∑ y, ENNReal.ofReal ((twoStates p h0 h1).pi y) *
    meetTime (twoStates p h0 h1) ![0, y] = ENNReal.ofReal p * kemenyTime (twoStates p h0 h1) := by
  rw [Fin.sum_univ_two, meetTime_of_met _ (met_pair.2 rfl), twoStates_meetTime,
    twoStates_kemenyTime, mul_zero, zero_add]
  rfl

end TwoStates

/-- **The constant `1` in Proposition 4.3 is best possible**: if a walk from any place and a walk
from the reversible law meet within `c` times Kemeny's constant, in the mean and for all irreducible
reversible chains with two states, then `c ≥ 1`. -/
theorem one_le_of_oneSided_bound {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ a,
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ ENNReal.ofReal c * kemenyTime C) :
    1 ≤ c := by
  have h1 : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ ≤ c := by
    intro n
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
    have h3 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.2 (by linarith)
    have h4 := hc (twoStates (1 - ((n : ℝ) + 2)⁻¹) (by linarith) (by linarith))
      twoStates_irreducible 0
    rw [twoStates_oneSided, twoStates_kemenyTime, mul_one, mul_one] at h4
    by_contra h
    exact absurd h4 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (not_le.1 h)))
  have h2 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := le_of_tendsto' h2 h1
  linarith

/-- The constant in Proposition 4.4 is at least `1`. -/
theorem one_le_of_pair_bound {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ x y,
    meetTime C ![x, y] ≤ ENNReal.ofReal c * kemenyTime C) : 1 ≤ c := by
  have h1 := hc (twoStates (1 / 2) (by norm_num) (by norm_num)) twoStates_irreducible 0 1
  rw [twoStates_meetTime, twoStates_kemenyTime, mul_one] at h1
  exact ENNReal.one_le_ofReal.1 h1

/-! ### The complete graph -/

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- A function that vanishes when two walks have met and decreases at a rate of at most `1` until
then is a lower bound for the mean first meeting time. -/
theorem le_meetTime_of {C : Rev V} {F : (ι → V) → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (hz : ∀ x ∈ Met ι V, F x = 0) (hF : ∀ x ∉ Met ι V, ∑ i, C.PL i F x ≤ 1) (x : ι → V) :
    ENNReal.ofReal (F x) ≤ meetTime C x := by
  refine le_meanHit (F := fun x => ENNReal.ofReal (F x)) (walks_ne_top C)
    (fun _ => ENNReal.ofReal_ne_top) (fun x hx => by rw [hz x hx, ENNReal.ofReal_zero])
    (fun x hx => ?_) x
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

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
  [DiscreteMeasurableSpace V] in
theorem notMem_met {x : ι → V} : x ∉ Met ι V ↔ Injective x := by
  constructor
  · intro h i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  · rintro h ⟨i, j, hne, hij⟩
    exact hne (h hij)

variable [Nontrivial V]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- On the complete graph each of `k` walks in different places jumps to the place of another one at
the rate `(k - 1) / (n - 1)`. -/
theorem complete_PL {x : ι → V} (hx : Injective x) (w : ℝ) (i : ι) :
    (complete V).PL i ((Met ι V)ᶜ.indicator fun _ => w) x =
      ((Fintype.card ι : ℝ) - 1) * (((Fintype.card V : ℝ) - 1)⁻¹ * w) := by
  have h1 : ∀ a, (complete V).q (x i) a * ((Met ι V)ᶜ.indicator (fun _ => w) (update x i (x i)) -
      (Met ι V)ᶜ.indicator (fun _ => w) (update x i a)) =
      if a ∈ (univ.erase i).image x then ((Fintype.card V : ℝ) - 1)⁻¹ * w else 0 := by
    intro a
    rw [update_eq_self, Set.indicator_of_mem (s := (Met ι V)ᶜ) (notMem_met.2 hx)]
    by_cases ha : a = x i
    · subst ha
      rw [update_eq_self, Set.indicator_of_mem (s := (Met ι V)ᶜ) (notMem_met.2 hx), sub_self,
        mul_zero, ite_eq_right]
      intro h
      obtain ⟨j, hj, h2⟩ := mem_image.1 h
      exact ne_of_mem_erase hj (hx h2)
    · have hq : (complete V).q (x i) a = ((Fintype.card V : ℝ) - 1)⁻¹ := by
        change (if x i = a then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) = _
        rw [ite_eq_right (Ne.symm ha)]
      rw [hq]
      by_cases h : a ∈ (univ.erase i).image x
      · obtain ⟨j, hj, h2⟩ := mem_image.1 h
        have hji := ne_of_mem_erase hj
        rw [ite_eq_left h, Set.indicator_of_notMem (s := (Met ι V)ᶜ), sub_zero]
        exact not_not.2 ⟨i, j, hji.symm, by rw [update_self, update_of_ne hji, h2]⟩
      · rw [ite_eq_right h, Set.indicator_of_mem (s := (Met ι V)ᶜ), sub_self, mul_zero]
        refine notMem_met.2 fun b c hbc => ?_
        have h3 : ∀ b, b ≠ i → a ≠ x b := fun b hb h2 =>
          h (mem_image.2 ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩, h2.symm⟩)
        by_cases hb : b = i <;> by_cases hc : c = i
        · rw [hb, hc]
        · rw [hb, update_self, update_of_ne hc] at hbc
          exact absurd hbc (h3 c hc)
        · rw [hc, update_self, update_of_ne hb] at hbc
          exact absurd hbc.symm (h3 b hb)
        · rw [update_of_ne hb, update_of_ne hc] at hbc
          exact hx hbc
  unfold Rev.PL Rev.L
  rw [sum_congr rfl fun a _ => h1 a, sum_ite_mem, univ_inter, sum_const,
    card_image_of_injective _ hx, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]

/-- **The complete graph**: the mean first meeting time of `k ≥ 2` walks in different places is
`(n - 1) / (k (k - 1))`. -/
theorem complete_meetTime (hk : 2 ≤ Fintype.card ι) {x : ι → V} (hx : Injective x) :
    meetTime (complete V) x = ENNReal.ofReal (((Fintype.card V : ℝ) - 1) /
      ((Fintype.card ι : ℝ) * (Fintype.card ι - 1))) := by
  have hn := one_lt_card_real (V := V)
  have hk' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hK : (0 : ℝ) < (Fintype.card ι : ℝ) * (Fintype.card ι - 1) :=
    mul_pos (by linarith) (by linarith)
  set w : ℝ := ((Fintype.card V : ℝ) - 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hK.le
  have h0 : ∀ y : ι → V, 0 ≤ (Met ι V)ᶜ.indicator (fun _ => w) y := fun y =>
    Set.indicator_nonneg (fun _ _ => hw0) y
  have hF : ∀ y ∉ Met ι V, ∑ i, (complete V).PL i ((Met ι V)ᶜ.indicator fun _ => w) y = 1 := by
    intro y hy
    rw [sum_congr rfl fun i _ => complete_PL (notMem_met.1 hy) w i, sum_const, card_univ,
      nsmul_eq_mul, hw]
    have h2 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    field_simp
  have h1 : (Met ι V)ᶜ.indicator (fun _ => w) x = w :=
    Set.indicator_of_mem (s := (Met ι V)ᶜ) (notMem_met.2 hx) _
  rw [← h1]
  exact le_antisymm (meetTime_le_of h0 (fun y hy => (hF y hy).ge) x)
    (le_meetTime_of h0 (fun y hy => Set.indicator_of_notMem (s := (Met ι V)ᶜ) (not_not.2 hy) _)
      (fun y hy => (hF y hy).le) x)

/-- Kemeny's constant of the complete graph is `(n - 1)² / n`. -/
theorem complete_kemenyTime : kemenyTime (complete V) =
    ENNReal.ofReal (((Fintype.card V : ℝ) - 1) ^ 2 / Fintype.card V) := by
  have x : V := Classical.arbitrary V
  have hn := one_lt_card_real (V := V)
  rw [kemenyTime_eq_ofReal complete_isHit complete_irreducible, ← complete_isHit.kemeny_eq x]
  congr 1
  change ∑ z, (Fintype.card V : ℝ)⁻¹ * (if x = z then 0 else (Fintype.card V : ℝ) - 1) = _
  rw [← add_sum_erase _ _ (mem_univ x), ite_eq_left rfl, mul_zero, zero_add,
    sum_congr rfl fun y hy => by rw [ite_eq_right (ne_of_mem_erase hy).symm], sum_const,
    card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]
  have h2 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  field_simp

/-- **`k` walks from the uniform law on the complete graph**: the probability that they start in
different places, times the mean time from there. -/
theorem complete_sum_meetTime (hk : 2 ≤ Fintype.card ι) :
    ∑ x : ι → V, ENNReal.ofReal (∏ i, (complete V).pi (x i)) * meetTime (complete V) x =
      ENNReal.ofReal ((Fintype.card V).descFactorial (Fintype.card ι) /
        (Fintype.card V : ℝ) ^ Fintype.card ι *
          (((Fintype.card V : ℝ) - 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)))) := by
  classical
  have h1 : ∀ x : ι → V, ENNReal.ofReal (∏ i, (complete V).pi (x i)) * meetTime (complete V) x =
      if Injective x then ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ ^ Fintype.card ι *
        (((Fintype.card V : ℝ) - 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)))) else 0 := by
    intro x
    split_ifs with h
    · rw [complete_meetTime hk h,
        ← ENNReal.ofReal_mul (prod_nonneg fun i _ => ((complete V).pi_pos _).le)]
      congr 2
      change ∏ _i : ι, (Fintype.card V : ℝ)⁻¹ = _
      rw [prod_const, card_univ]
    · rw [meetTime_of_met _ (not_not.1 fun h' => h (notMem_met.1 h')), mul_zero]
  have h2 : #{x : ι → V | Injective x} = (Fintype.card V).descFactorial (Fintype.card ι) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding ι V),
      Fintype.card_embedding_eq]
  rw [sum_congr rfl fun x _ => h1 x, ← sum_filter, sum_const, h2, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), inv_pow]
  congr 1
  ring

/-- **The constant in Proposition 4.2 is best possible for every number of walks**: if the mean time
of the first meeting of `k` walks from the reversible law is at most `c` times Kemeny's constant for
all finite irreducible reversible chains, then `c ≥ 1 / (k (k - 1))`. -/
theorem inv_le_of_meet_bound (hk : 2 ≤ Fintype.card ι) {c : ℝ}
    (hc : ∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      ∑ x : ι → Fin (n + 2), ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
        ENNReal.ofReal c * kemenyTime C) :
    1 / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) ≤ c := by
  have hk' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hK : (0 : ℝ) < (Fintype.card ι : ℝ) * (Fintype.card ι - 1) :=
    mul_pos (by linarith) (by linarith)
  have hm : ENNReal.ofReal c = ENNReal.ofReal (max c 0) := by
    rcases le_total c 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  have h1 : ∀ n : ℕ, ((n + 2).descFactorial (Fintype.card ι) : ℝ) /
      ((n + 2 : ℕ) : ℝ) ^ Fintype.card ι * (1 / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1))) ≤
        max c 0 := by
    intro n
    have h2 := hc n (complete (Fin (n + 2))) complete_irreducible
    have hN : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hN' : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
    rw [complete_sum_meetTime hk, complete_kemenyTime, Fintype.card_fin, hm,
      ← ENNReal.ofReal_mul hm0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : max c 0 * ((((n + 2 : ℕ) : ℝ) - 1) ^ 2 / ((n + 2 : ℕ) : ℝ)) ≤
        max c 0 * (((n + 2 : ℕ) : ℝ) - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hm0
      rw [div_le_iff₀ hN', sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hN.le
    refine le_of_mul_le_mul_right ?_ hN
    refine le_trans (le_of_eq ?_) (h2.trans h3)
    ring
  have h2 : Tendsto (fun n : ℕ => ((n + 2).descFactorial (Fintype.card ι) : ℝ) /
      ((n + 2 : ℕ) : ℝ) ^ Fintype.card ι * (1 / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1))))
      atTop (𝓝 (1 * (1 / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1))))) := by
    refine Tendsto.mul_const _ ?_
    have hz : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ Fintype.card ι) ≠ 0 :=
      eventually_atTop.2 ⟨1, fun n hn =>
        pow_ne_zero _ (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn)⟩
    have h3 := (Asymptotics.isEquivalent_iff_tendsto_one hz).1
      (isEquivalent_descFactorial (Fintype.card ι))
    exact h3.comp (tendsto_add_atTop_nat 2)
  have h3 := le_of_tendsto' h2 h1
  rw [one_mul] at h3
  rcases le_total c 0 with h | h
  · rw [max_eq_right h] at h3
    exact absurd h3 (not_le.2 (one_div_pos.2 hK))
  · rwa [max_eq_left h] at h3

end Coal
