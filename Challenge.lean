module

public import Mathlib

/-!
# The mean coalescence time of reversible random walks is less than the maximal commute time

The main results of the paper <https://hexagonmath.org/2612.06349>, numbered as in version 2, and
all definitions that they need.  `Solution.lean` proves them with the library `Coal`.

**The question.**  A walker starts at every place of a finite reversible Markov chain.  The walkers
move independently, and when two of them are at the same place, they merge and go on as one.  How
long does it take, on average, until one walker is left?  By duality this is also the mean time to
consensus in the voter model, if all opinions are different at the start.

**In the comments** `E C` is this mean time, `t_com` the largest mean time of a round trip between
two places, `t_hit` the largest mean hitting time, `τ₀` Kemeny's constant, `π` the reversible law.

**The definitions.**  A chain in continuous time consists of the states that it visits, a Markov
chain in discrete time given by Mathlib's Ionescu-Tulcea theorem, and of independent exponential
waiting times.  All mean times are integrals over this probability space, with values in `[0, ∞]`.
If a chain isn't irreducible, then `t_com = τ₀ = ∞`, and bounds by them say nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

namespace Coal

/-! ## Markov chains and their mean times -/
section Chains
variable {S : Type*} [MeasurableSpace S]

open Classical in
/-- The transition laws `κ` as a kernel.  Lean wants every `κ s` to be a probability measure, so a
state where it isn't is never left.  This doesn't happen below: all total jump rates are finite, and
in a connected graph with at least two vertices every vertex has a neighbour. -/
noncomputable def toKernel [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) :
    Kernel S S :=
  Kernel.ofFunOfCountable fun s => if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s

instance isMarkovKernel_toKernel [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) :
    IsMarkovKernel (toKernel κ) := ⟨fun s => by
  classical
  change IsProbabilityMeasure (if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s)
  split_ifs with h
  exacts [h, inferInstance]⟩

/-- The law of the trajectory `ω 0, ω 1, ω 2, …` of the Markov chain in discrete time with
transition laws `κ` that starts in the state `s₀`. -/
noncomputable def chain [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) (s₀ : S) :
    Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) fun n =>
    (toKernel κ).comap (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

omit [MeasurableSpace S] in
/-- The number of steps until the trajectory is in `A`; it is `∞` if it never is. -/
noncomputable def hitStep (A : Set S) (ω : ℕ → S) : ℝ≥0∞ := ⨅ (n : ℕ) (_ : ω n ∈ A), (n : ℝ≥0∞)

/-- **The mean number of steps** until the chain in discrete time with transition laws `κ`, started
in `s₀`, is in `A`. -/
noncomputable def meanSteps [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S)
    (A : Set S) (s₀ : S) : ℝ≥0∞ := ∫⁻ ω, hitStep A ω ∂chain κ s₀

/-- The law of the next state, for a chain that jumps from `s` into a set `B` at rate `rate s B`.
A state with total rate `0` is never left. -/
noncomputable def jump (rate : S → Measure S) (s : S) : Measure S :=
  if rate s Set.univ = 0 then Measure.dirac s else (rate s Set.univ)⁻¹ • rate s

/-- **The Markov chain in continuous time** with jump rates `rate`, started in `s₀`: the states
`ω.1 0, ω.1 1, …` that it visits, and independent exponential variables `ω.2 0, ω.2 1, …` with mean
`1`. -/
noncomputable def ctmc [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S) (s₀ : S) :
    Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (chain (jump rate) s₀).prod (Measure.infinitePi fun _ => expMeasure 1)

/-- The time at which the `n`-th state is entered.  The time spent in a state is exponential, with
mean one over the total jump rate. -/
noncomputable def enter (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range n, ENNReal.ofReal (ω.2 k) / rate (ω.1 k) Set.univ

/-- At time `t` the chain is in the state `s`. -/
def StateAt (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (t : ℝ≥0∞) (s : S) : Prop :=
  ∃ n, enter rate ω n ≤ t ∧ t < enter rate ω (n + 1) ∧ ω.1 n = s

/-- The first time at which the chain is in `A`; it is `∞` if there is no such time. -/
noncomputable def hit (rate : S → Measure S) (A : Set S) (ω : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  sInf {t | ∃ s ∈ A, StateAt rate ω t s}

/-- **The mean time** until the chain in continuous time, started in `s₀`, is in `A`.  The library
proves that `hit` is measurable almost everywhere (`Coal.aemeasurable_hit`). -/
noncomputable def meanHit [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S)
    (A : Set S) (s₀ : S) : ℝ≥0∞ := ∫⁻ ω, hit rate A ω ∂ctmc rate s₀

end Chains

/-! ## Reversible chains, and walkers that merge -/

/-- **A finite reversible chain** in continuous time: the walk jumps from `x` to `y` at rate
`q x y`.  A rate `q x x` has no effect, because a jump from `x` to `x` changes nothing. -/
structure Rev (V : Type*) [Fintype V] where
  /-- The reversible law. -/
  pi : V → ℝ
  /-- The jump rates. -/
  q : V → V → ℝ
  pi_pos : ∀ x, 0 < pi x
  pi_sum : ∑ x, pi x = 1
  q_nonneg : ∀ x y, 0 ≤ q x y
  rev : ∀ x y, pi x * q x y = pi y * q y x

section Walks
variable {V : Type*} [Fintype V]

/-- Every place can be reached from every other one. -/
def Rev.Irreducible (C : Rev V) : Prop := ∀ x y, Relation.ReflTransGen (fun a b => 0 < C.q a b) x y

variable [MeasurableSpace V]

/-- One walker: it jumps from `x` to `y` at rate `q x y`. -/
noncomputable def walkRate (C : Rev V) (x : V) : Measure V :=
  ∑ y, ENNReal.ofReal (C.q x y) • Measure.dirac y

/-- Merging walkers, `A` the set of occupied places.  Each walker moves independently of the others:
the one at `v` jumps to `y` at rate `q v y`.  If there is a walker at `y` already, the two merge. -/
noncomputable def mergeRate [DecidableEq V] (C : Rev V) (A : Finset V) : Measure (Finset V) :=
  ∑ v ∈ A, ∑ y, ENNReal.ofReal (C.q v y) • Measure.dirac (insert y (A.erase v))

variable [DiscreteMeasurableSpace V]

/-- **The mean coalescence time**: the mean time until merging walkers, one at each place of `A` at
the start, have become one walker. -/
noncomputable def mergeTime [DecidableEq V] (C : Rev V) (A : Finset V) : ℝ≥0∞ :=
  meanHit (mergeRate C) {B | B.card ≤ 1} A

/-- The mean time in which one walker that starts at `x` reaches `y`. -/
noncomputable def hitTime (C : Rev V) (x y : V) : ℝ≥0∞ := meanHit (walkRate C) {y} x

/-- **The largest commute time**: the largest mean time of a round trip between two places. -/
noncomputable def commuteTime (C : Rev V) : ℝ≥0∞ := ⨆ x, ⨆ y, hitTime C x y + hitTime C y x

/-- **Kemeny's constant**: the mean time that one walker needs to go from a random place to an
independent random place, both chosen from the reversible law. -/
noncomputable def kemenyTime (C : Rev V) : ℝ≥0∞ :=
  ∑ x, ∑ z, ENNReal.ofReal (C.pi x * C.pi z) * hitTime C x z

end Walks

/-! ## Independent walks that go on when they meet -/
section Meetings
variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two of the walks are at the same place; `x i` is the place of the walk `i`. -/
def Met (ι V : Type*) : Set (ι → V) := {x | ∃ i j, i ≠ j ∧ x i = x j}

variable [MeasurableSpace V]

/-- **Independent walks**, `x i` the place of the walk `i`: each of them jumps from its place `v` to
`a` at rate `q v a`, whatever the others do. -/
noncomputable def walksRate (C : Rev V) (x : ι → V) : Measure (ι → V) :=
  ∑ i, ∑ a, ENNReal.ofReal (C.q (x i) a) • Measure.dirac (update x i a)

/-- **The mean time until two of the walks are at the same place for the first time**, if they start
at the places `x`. -/
noncomputable def meetTime [DiscreteMeasurableSpace V] (C : Rev V) (x : ι → V) : ℝ≥0∞ :=
  meanHit (walksRate C) (Met ι V) x

end Meetings

/-! ## Voter models -/
section Voters
variable {V : Type*} [Fintype V] [DecidableEq V] {O : Type*} [MeasurableSpace O]

/-- All places have the same opinion. -/
def Consensus (V O : Type*) : Set (V → O) := {ξ | ∀ x y, ξ x = ξ y}

/-- **The voter model** in continuous time, `ξ x` the opinion of `x`: the place `v` takes the
opinion of `y` at rate `q v y`. -/
noncomputable def voterRate (C : Rev V) (ξ : V → O) : Measure (V → O) :=
  ∑ v, ∑ y, ENNReal.ofReal (C.q v y) • Measure.dirac (update ξ v (ξ y))

/-- **The mean time to consensus**, from the opinions `ξ` at the start. -/
noncomputable def consensusTime [Fintype O] [DiscreteMeasurableSpace O] (C : Rev V) (ξ : V → O) :
    ℝ≥0∞ := meanHit (voterRate C) (Consensus V O) ξ

/-- **One step of death-birth updating**: a uniformly random vertex `v` takes the type of a
uniformly random neighbour `y`. -/
noncomputable def deathBirth (G : SimpleGraph V) [DecidableRel G.Adj] (ξ : V → O) :
    Measure (V → O) :=
  ∑ v, ∑ y ∈ G.neighborFinset v, ((Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree v : ℝ≥0∞)⁻¹) •
    Measure.dirac (update ξ v (ξ y))

/-- **One step of birth-death updating**: a uniformly random vertex `y` gives its type to a
uniformly random neighbour `v`. -/
noncomputable def birthDeath (G : SimpleGraph V) [DecidableRel G.Adj] (ξ : V → O) :
    Measure (V → O) :=
  ∑ y, ∑ v ∈ G.neighborFinset y, ((Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree y : ℝ≥0∞)⁻¹) •
    Measure.dirac (update ξ v (ξ y))

end Voters

/-! ## The results -/

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
variable {O : Type*} [Fintype O] [DecidableEq O] [MeasurableSpace O] [DiscreteMeasurableSpace O]

/-- **Theorem 1.1.**  `E C ≤ (1 - (2/3) ∑ π³) t_com < t_com ≤ 2 t_hit` for every irreducible
reversible chain with at least two states.  In the paper a walker starts at every place, so `A` is
the whole of `V`; here the walkers may start from any set `A` of places. -/
theorem theorem_1_1 [Nontrivial V] (C : Rev V) (hC : C.Irreducible) (A : Finset V) :
    mergeTime C A ≤ ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C ∧
    ENNReal.ofReal (1 - 2 / 3 * ∑ x, C.pi x ^ 3) * commuteTime C < commuteTime C ∧
    commuteTime C ≤ 2 * ⨆ x, ⨆ y, hitTime C x y := by sorry

/-- **The complete graph**, after Theorem 1.1.  If the walk jumps at rate `1` to a uniformly random
other one of `n` places, then `E C = (n - 1)² / n`, `t_hit = n - 1` and `t_com = 2 (n - 1)`. -/
theorem complete_graph [Nontrivial V] (C : Rev V)
    (hC : ∀ x y, C.q x y = if x = y then 0 else ((Fintype.card V : ℝ) - 1)⁻¹) :
    let n : ℝ := Fintype.card V
    mergeTime C univ = ENNReal.ofReal ((n - 1) ^ 2 / n) ∧
    (⨆ x, ⨆ y, hitTime C x y) = ENNReal.ofReal (n - 1) ∧
    commuteTime C = ENNReal.ofReal (2 * (n - 1)) := by sorry

/-- **The constants in Theorem 1.1.**  If `E C ≤ c t_hit` for all irreducible reversible chains,
then `c ≥ 1`.  If `E C ≤ c t_com` for all of them, then `c ≥ 1/2`. -/
theorem theorem_1_1_constants (c : ℝ) :
    ((∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      mergeTime C univ ≤ ENNReal.ofReal c * ⨆ x, ⨆ y, hitTime C x y) → 1 ≤ c) ∧
    ((∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      mergeTime C univ ≤ ENNReal.ofReal c * commuteTime C) → 1 / 2 ≤ c) := by sorry

/-- **Duality.**  The mean time to consensus in the voter model, if all opinions are different at
the start, is the mean coalescence time. -/
theorem voter_duality (C : Rev V) : consensusTime C (id : V → V) = mergeTime C univ := by sorry

/-- **Remark 2.3.**  The voter model may start from any opinions `ξ`.  The mean time to consensus is
at most `(1 - (2/3) ∑ π(A_o)³) t_com`, where `A_o` is the set of places with the opinion `o`. -/
theorem remark_2_3 (C : Rev V) (ξ : V → O) : consensusTime C ξ ≤
    ENNReal.ofReal (1 - 2 / 3 * ∑ o, (∑ x with ξ x = o, C.pi x) ^ 3) * commuteTime C := by sorry

/-- **Theorem 1.2.**  On a connected graph with `N ≥ 2` vertices the mean number of steps until one
type is left is less than `(4/27 + 3/N) N⁴` for death-birth updating, and less than `(9/4) N⁴` and
`(1/4 + 9 N^(-1/3) + 9 N^(-2/3)) N⁴` for birth-death updating.  In the paper every vertex starts
with its own type; here the types `ξ` at the start are arbitrary. -/
theorem theorem_1_2 {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hG : G.Connected) (ξ : W → O) :
    let N : ℝ := Fintype.card W
    meanSteps (deathBirth G) (Consensus W O) ξ < ENNReal.ofReal ((4 / 27 + 3 / N) * N ^ 4) ∧
    meanSteps (birthDeath G) (Consensus W O) ξ < ENNReal.ofReal (9 / 4 * N ^ 4) ∧
    meanSteps (birthDeath G) (Consensus W O) ξ <
      ENNReal.ofReal ((1 / 4 + 9 * N ^ (-(1 / 3) : ℝ) + 9 * N ^ (-(2 / 3) : ℝ)) * N ^ 4) := by sorry

/-- **Theorem 1.3.**  `E C ≤ 50 τ₀`, from any set `A` of places at the start. -/
theorem theorem_1_3 (C : Rev V) (A : Finset V) : mergeTime C A ≤ 50 * kemenyTime C := by sorry

/-- **Proposition 4.2.**  Let `k ≥ 2` independent walks start from the reversible law.  The mean
time until two of them are at the same place is at most `τ₀ / (k (k - 1))`.  For `k = 2` this is the
inequality in Proposition 4.1. -/
theorem proposition_4_2 (C : Rev V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ x : Fin k → V, ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
      kemenyTime C / (k * (k - 1) : ℕ) := by sorry

/-- **The constant in Proposition 4.2** is best possible for every `k`. -/
theorem proposition_4_2_constant {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : ∀ (n : ℕ) (C : Rev (Fin (n + 2))), C.Irreducible →
      ∑ x : Fin k → Fin (n + 2), ENNReal.ofReal (∏ i, C.pi (x i)) * meetTime C x ≤
        ENNReal.ofReal c * kemenyTime C) : 1 / ((k : ℝ) * (k - 1)) ≤ c := by sorry

/-- **Proposition 4.3.**  One walk starts at `a`, an independent one from the reversible law.  Let
`F(a)` be the mean time until they are at the same place, `E_x H_a` the mean hitting time of `a`
from `x` and `D = ∑ π(x) π(y) |E_x H_a - E_y H_a|`.  Then `F(a) ≤ τ₀/2 + D/4 < τ₀`. -/
theorem proposition_4_3 [Nontrivial V] (C : Rev V) (hC : C.Irreducible) (a : V) :
    let D := ∑ x, ∑ y, C.pi x * C.pi y * |(hitTime C x a).toReal - (hitTime C y a).toReal|
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ kemenyTime C / 2 + ENNReal.ofReal (D / 4) ∧
    kemenyTime C / 2 + ENNReal.ofReal (D / 4) < kemenyTime C := by sorry

/-- **Proposition 4.3, the general part.**  Let `G(x, z) = E_π H_z - E_x H_z`.  If the first walk
starts from a law `μ` with `∑ μ(x) G(x, z) ≥ -t` for all `z`, then `∑ μ(x) F(x) ≤ (τ₀ + t)/2`. -/
theorem proposition_4_3_general (C : Rev V) (hC : C.Irreducible) {μ : V → ℝ} (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) {t : ℝ} (ht : ∀ z, -t ≤
      ∑ x, μ x * ((∑ y, C.pi y * (hitTime C y z).toReal) - (hitTime C x z).toReal)) :
    ∑ x, ENNReal.ofReal (μ x) * ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![x, y] ≤
      (kemenyTime C + ENNReal.ofReal t) / 2 := by sorry

/-- **The constant `1` in Proposition 4.3** is best possible, even for chains with two states. -/
theorem proposition_4_3_constant {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ a,
    ∑ y, ENNReal.ofReal (C.pi y) * meetTime C ![a, y] ≤ ENNReal.ofReal c * kemenyTime C) :
    1 ≤ c := by sorry

/-- **Proposition 4.4.**  Two independent walks from any two places `x` and `y` are at the same
place for the first time after a mean time of at most `(3/2) τ₀`. -/
theorem proposition_4_4 (C : Rev V) (x y : V) :
    meetTime C ![x, y] ≤ 3 / 2 * kemenyTime C := by sorry

/-- **The constant in Proposition 4.4** can't be less than `1`. -/
theorem proposition_4_4_constant {c : ℝ} (hc : ∀ C : Rev (Fin 2), C.Irreducible → ∀ x y,
    meetTime C ![x, y] ≤ ENNReal.ofReal c * kemenyTime C) : 1 ≤ c := by sorry

end Coal
