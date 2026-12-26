module

public import Coal.Dual

/-!
**The mean coalescence time of a finite reversible chain is less than its largest commute time.**

The theorem is stated for the random processes themselves: walkers that move in continuous time with
independent exponential waiting times and merge when they meet, and the voter model.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {O : Type*} [Fintype O] [DecidableEq O] [MeasurableSpace O] [DiscreteMeasurableSpace O]

omit [DecidableEq V] [DecidableEq O] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  [MeasurableSpace O] [DiscreteMeasurableSpace O] in
/-- The factor in front of the commute time is positive. -/
theorem factor_pos {p : O → ℝ} (h0 : ∀ o, 0 ≤ p o) (h1 : ∑ o, p o = 1) :
    0 < 1 - 2 / 3 * ∑ o, p o ^ 3 := by
  have h2 : ∑ o, p o ^ 3 ≤ ∑ o, p o := by
    refine sum_le_sum fun o _ => ?_
    have : p o ≤ 1 := by
      rw [← h1]
      exact single_le_sum (fun o _ => h0 o) (mem_univ o)
    calc p o ^ 3 ≤ p o ^ 1 := pow_le_pow_of_le_one (h0 o) this (by norm_num)
      _ = p o := pow_one _
  linarith

omit [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace O]
  [DiscreteMeasurableSpace O] in
theorem sum_opinions (C : Rev V) (ξ : V → O) : ∑ o, ∑ x with ξ x = o, C.pi x = 1 := by
  rw [sum_fiberwise, C.pi_sum]

omit [DecidableEq V] in
theorem hitTime_le_commuteTime (C : Rev V) (x y : V) :
    hitTime C x y + hitTime C y x ≤ commuteTime C :=
  le_iSup₂ (f := fun x y => hitTime C x y + hitTime C y x) x y

/-- **Theorem (voter model).**  For every finite reversible chain and all opinions `ξ` at the start,
the mean time to consensus is at most `1 - (2 / 3) * ∑ o, p o ^ 3` times the largest commute time,
where `p o` is the mass of the places that hold the opinion `o` at the start. -/
theorem consensusTime_le (C : Rev V) (ξ : V → O) : consensusTime C ξ ≤
    ENNReal.ofReal (1 - 2 / 3 * ∑ o, (∑ x with ξ x = o, C.pi x) ^ 3) * commuteTime C := by
  have hc := factor_pos (p := fun o => ∑ x with ξ x = o, C.pi x)
    (fun o => sum_nonneg fun x _ => (C.pi_pos x).le) (sum_opinions C ξ)
  by_cases htop : commuteTime C = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    exact le_top
  have hle : ∀ x y, before₁ C x y ≤ hitTime C x y := fun x y => mean_spent_le (walk_ne_top C)
  have hfin : ∀ x y, before₁ C x y ≠ ∞ := fun x y =>
    ne_top_of_le_ne_top htop ((hle x y).trans (le_self_add.trans (hitTime_le_commuteTime C x y)))
  set T := (commuteTime C).toReal with hT
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have h1 : ∀ x y, (before₁ C x y).toReal + (before₁ C y x).toReal ≤ T := by
    intro x y
    rw [← ENNReal.toReal_add (hfin x y) (hfin y x)]
    exact ENNReal.toReal_mono htop
      ((add_le_add (hle x y) (hle y x)).trans (hitTime_le_commuteTime C x y))
  have h2 := consensusTime_le_of (isHit hfin) (fun _ _ => ENNReal.toReal_nonneg) h1 hT0 ξ
  have h3 := Rev.total_le (isHit hfin) (fun _ _ => ENNReal.toReal_nonneg) h1 hT0 ξ
  refine h2.trans ((ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul hc.le, hT, ENNReal.ofReal_toReal htop]

/-- **Theorem (merging walkers).**  For every finite reversible chain, the mean time until merging
walkers, one at each place of `A` at the start, have become one walker is at most
`1 - (2 / 3) * ∑ x, pi x ^ 3` times the largest commute time. -/
theorem mergeTime_le_commuteTime (C : Rev V) (A : Finset V) : mergeTime C A ≤
    ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C := by
  refine (mergeTime_le_univ C A).trans ?_
  rw [mergeTime_eq_consensusTime]
  refine (consensusTime_le C (id : V → V)).trans (le_of_eq ?_)
  congr 4
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [sum_filter]
  simp

omit [DecidableEq V] in
/-- The largest commute time is at most twice the largest mean hitting time. -/
theorem commuteTime_le_hitTime (C : Rev V) : commuteTime C ≤ 2 * ⨆ x, ⨆ y, hitTime C x y := by
  refine iSup₂_le fun x y => ?_
  rw [two_mul]
  exact add_le_add (le_iSup₂ (f := fun x y => hitTime C x y) x y)
    (le_iSup₂ (f := fun x y => hitTime C x y) y x)

/-! ### Irreducible chains -/

theorem commuteTime_lt_top {C : Rev V} (hC : C.Irreducible) : commuteTime C < ∞ := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  have h1 : ∀ x y, hitTime C x y + hitTime C y x = ENNReal.ofReal (m x y + m y x) := by
    intro x y
    unfold hitTime
    rw [meanHit_walk hC hm, meanHit_walk hC hm, ENNReal.ofReal_add (hm.nonneg hC _ _)
      (hm.nonneg hC _ _)]
  unfold commuteTime
  simp only [h1]
  have h2 : ∀ x y, ENNReal.ofReal (m x y + m y x) ≤
      ENNReal.ofReal (∑ x, ∑ y, (m x y + m y x)) := by
    intro x y
    have h0 : ∀ x y, 0 ≤ m x y + m y x := fun x y =>
      add_nonneg (hm.nonneg hC _ _) (hm.nonneg hC _ _)
    refine ENNReal.ofReal_le_ofReal ?_
    exact (single_le_sum (f := fun y => m x y + m y x) (fun y _ => h0 x y) (mem_univ y)).trans
      (single_le_sum (f := fun x => ∑ y, (m x y + m y x)) (fun x _ => sum_nonneg fun y _ => h0 x y)
        (mem_univ x))
  exact (iSup₂_le h2).trans_lt ENNReal.ofReal_lt_top

theorem commuteTime_pos [Nontrivial V] (C : Rev V) : 0 < commuteTime C := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  refine lt_of_lt_of_le ?_ (le_self_add.trans (hitTime_le_commuteTime C x y))
  refine lt_of_lt_of_le ?_ (mean_spent_le (walk_ne_top C))
  rw [mean_spent_step (walk_ne_top C) (show x ∉ ({y} : Set V) from hxy)]
  exact lt_of_lt_of_le (ENNReal.inv_pos.2 (walk_ne_top C x)) le_self_add

/-- The bound in the main theorem is less than the largest commute time. -/
theorem factor_mul_commuteTime_lt [Nontrivial V] {C : Rev V} (hC : C.Irreducible) :
    ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C < commuteTime C := by
  have h1 : ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    have : 0 < ∑ x, C.pi x ^ 3 := sum_pos (fun x _ => pow_pos (C.pi_pos x) 3) univ_nonempty
    linarith
  calc _ < 1 * commuteTime C :=
        ENNReal.mul_lt_mul_left (commuteTime_pos C).ne' (commuteTime_lt_top hC).ne h1
    _ = _ := one_mul _

/-- **Theorem.**  For an irreducible reversible chain with at least two states the mean coalescence
time is less than the largest commute time. -/
theorem mergeTime_lt_commuteTime [Nontrivial V] {C : Rev V} (hC : C.Irreducible) (A : Finset V) :
    mergeTime C A < commuteTime C :=
  (mergeTime_le_commuteTime C A).trans_lt (factor_mul_commuteTime_lt hC)

end Coal
