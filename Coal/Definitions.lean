module

public import Mathlib

/-!
# The definitions

Every definition that the main results need.  `Challenge.lean` has a copy of this text, so that the
statements can be read without the proofs.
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

end Coal
