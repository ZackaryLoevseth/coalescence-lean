module

public import Coal

/-!
# The proofs of the statements in `Challenge.lean`

The statements are the same.  The proofs come from the library `Coal`; `PROOF.md` explains them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
variable {O : Type*} [Fintype O] [DecidableEq O] [MeasurableSpace O] [DiscreteMeasurableSpace O]

theorem theorem_1_1 [Nontrivial V] (C : Rev V) (hC : C.Irreducible) (A : Finset V) :
    mergeTime C A ≤ ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C ∧
    ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C < commuteTime C ∧
    commuteTime C ≤ 2 * ⨆ x, ⨆ y, hitTime C x y :=
  ⟨mergeTime_le_commuteTime C A, factor_mul_commuteTime_lt hC, commuteTime_le_hitTime C⟩

theorem complete_graph [Nontrivial V] (C : Rev V)
    (hC : ∀ x y, C.q x y = if x = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) :
    let n : ℝ := Fintype.card V
    mergeTime C univ = ENNReal.ofReal ((n - 1) ^ 2 / n) ∧
    (⨆ x, ⨆ y, hitTime C x y) = ENNReal.ofReal (n - 1) ∧
    commuteTime C = ENNReal.ofReal (2 * (n - 1)) := by
  intro n
  have hn : 1 < n := one_lt_card_real
  rw [eq_complete hC]
  refine ⟨?_, complete_maxHit, ?_⟩
  · rw [complete_mergeTime univ_nonempty, card_univ]
    congr 1
    change (n - 1) * (1 - n⁻¹) = (n - 1) ^ 2 / n
    field_simp
  · rw [complete_commuteTime, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

theorem theorem_1_1_constants (c : ℝ) :
    ((∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      mergeTime C univ ≤ ENNReal.ofReal c * ⨆ x, ⨆ y, hitTime C x y) → 1 ≤ c) ∧
    ((∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      mergeTime C univ ≤ ENNReal.ofReal c * commuteTime C) → 1 / 2 ≤ c) :=
  ⟨one_le_of_bound, half_le_of_bound⟩

theorem voter_duality (C : Rev V) : consensusTime C (id : V → V) = mergeTime C univ :=
  (mergeTime_eq_consensusTime C).symm

theorem remark_2_3 (C : Rev V) (ξ : V → O) : consensusTime C ξ ≤
    ENNReal.ofReal (1 - 2 / 3 * ∑ o, (∑ x with ξ x = o, C.pi x) ^ 3) * commuteTime C :=
  consensusTime_le C ξ

theorem theorem_1_2 {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hG : G.Connected) (ξ : W → O) :
    let N : ℝ := Fintype.card W
    meanSteps (deathBirth G) (Consensus W O) ξ < ENNReal.ofReal ((4 / 27 + 3 / N) * N ^ 4) ∧
    meanSteps (birthDeath G) (Consensus W O) ξ < ENNReal.ofReal (9 / 4 * N ^ 4) ∧
    meanSteps (birthDeath G) (Consensus W O) ξ <
      ENNReal.ofReal ((1 / 4 + 9 * N ^ (-(1 / 3) : ℝ) + 9 * N ^ (-(2 / 3) : ℝ)) * N ^ 4) := by
  intro N
  have hN : 0 < N := zero_lt_one.trans one_lt_card_real
  refine ⟨(deathBirth_lt hG ξ).trans_eq ?_, birthDeath_lt hG ξ, birthDeath_lt_quarter hG ξ⟩
  congr 1
  change 4 / 27 * N ^ 4 + 3 * N ^ 3 = (4 / 27 + 3 / N) * N ^ 4
  field_simp

theorem theorem_1_3 (C : Rev V) (A : Finset V) : mergeTime C A ≤ 50 * kemenyTime C :=
  mergeTime_le C A

theorem proposition_4_2 (C : Rev V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ x : Fin k → V, ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
      kemenyTime C / (k * (k - 1) : ℕ) := by
  have h := sum_meetTime_le (ι := Fin k) C (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin] at h

theorem proposition_4_2_constant {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : ∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      ∑ x : Fin k → Fin (n + 2), ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
        ENNReal.ofReal c * kemenyTime C) : 1 / ((k : ℝ) * (k - 1)) ≤ c := by
  have h := inv_le_of_meet_bound (ι := Fin k) (by rwa [Fintype.card_fin]) hc
  rwa [Fintype.card_fin] at h

theorem proposition_4_3 [Nontrivial V] (C : Rev V) (hC : C.Irreducible) (a : V) :
    let D := ∑ x, ∑ y, C.pi x * C.pi y * |(hitTime C x a).toReal - (hitTime C y a).toReal|
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ kemenyTime C / 2 + ENNReal.ofReal (D / 4) ∧
    kemenyTime C / 2 + ENNReal.ofReal (D / 4) < kemenyTime C := by
  intro D
  have h : D / 4 = 1 / 4 * ∑ y, C.pi y * ∑ x, C.pi x *
      |(hitTime C x a).toReal - (hitTime C y a).toReal| := by
    have e : D = ∑ y, C.pi y * ∑ x, C.pi x *
        |(hitTime C x a).toReal - (hitTime C y a).toReal| := by
      change ∑ x, ∑ y, _ = _
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [e]
    ring
  rw [h]
  exact oneSided_meetTime_le hC a

theorem proposition_4_3_general (C : Rev V) (hC : C.Irreducible) {μ : V → ℝ} (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) {t : ℝ} (ht : ∀ z, -t ≤
      ∑ x, μ x * ((∑ y, C.pi y * (hitTime C y z).toReal) - (hitTime C x z).toReal)) :
    ∑ x, ENNReal.ofReal (μ x) * ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![x, y] ≤
      (kemenyTime C + ENNReal.ofReal t) / 2 :=
  sum_oneSided_meetTime_le hC h0 h1 ht

theorem proposition_4_3_constant {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ a,
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ ENNReal.ofReal c * kemenyTime C) :
    1 ≤ c :=
  one_le_of_oneSided_bound hc

theorem proposition_4_4 (C : Rev V) (x y : V) :
    meetTime C ![x, y] ≤ 3 / 2 * kemenyTime C :=
  meetTime_pair_le C x y

theorem proposition_4_4_constant {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ x y,
    meetTime C ![x, y] ≤ ENNReal.ofReal c * kemenyTime C) : 1 ≤ c :=
  one_le_of_pair_bound hc

end Coal
