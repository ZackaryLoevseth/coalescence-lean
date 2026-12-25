# Lean proofs for "The mean coalescence time of reversible random walks is less than the maximal commute time"

The paper: https://hexagonmath.org/2612.06349. The numbers of theorems below are those of its version 2.

Everything here is proved in Lean 4 with Mathlib, for the random processes themselves: walkers in continuous time with independent exponential waiting times that merge when they meet, the voter model, and the two update rules on graphs. There is no `sorry` and no extra hypothesis, and the only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`). The proofs written out for a reader are in [PROOF.md](PROOF.md).

## What is proved

A walk moves on a finite set V, jumping from x to y at rate q(x,y), reversible with respect to π. C is the time until merging walkers, one at each place at the start, have become one walker. t_com is the largest mean round trip between two places, t_hit the largest mean hitting time, τ₀ is Kemeny's constant (the mean time from a π-random place to an independent π-random place).

| Paper | Statement | In Lean (`Coal.`) |
|---|---|---|
| Theorem 1.1 | E C ≤ (1 − (2/3)·Σπ³)·t_com, from every starting set | `mergeTime_le_commuteTime` |
| | E C < t_com ≤ 2·t_hit | `mergeTime_lt_commuteTime`, `commuteTime_le_hitTime` |
| Section 1, duality | E C is the mean time to consensus in the voter model with all opinions different | `mergeTime_eq_consensusTime` |
| Remark 2.3 | The bound for the voter model from any opinions at the start | `consensusTime_le` |
| After Theorem 1.1 | On the complete graph E C = (n − 1)²/n, t_hit = n − 1, t_com = 2(n − 1) | `complete_mergeTime`, `complete_maxHit`, `complete_commuteTime` |
| | So no constant below 1/2 is possible in front of t_com, and none below 1 in front of t_hit | `half_le_of_bound`, `one_le_of_bound` |
| Theorem 1.2 | Death–birth updating: fewer than (4/27)N⁴ + 3N³ steps on average | `deathBirth_lt` |
| | Birth–death updating: fewer than (9/4)N⁴ | `birthDeath_lt` |
| | Birth–death updating: fewer than (1/4 + 9N^(−1/3) + 9N^(−2/3))·N⁴. | `birthDeath_lt_quarter` |
| Theorem 1.3 | E C ≤ 50·τ₀, from every starting set | `mergeTime_le` |
| Proposition 4.1 | Two walks started from π meet in mean time at most τ₀/2 | `mean_mergeTime_le` |
| Proposition 4.2 | k ≥ 2 independent walks start from π. The first meeting of any two of them takes mean time at most τ₀/(k(k − 1)) | `sum_meetTime_le` |
| | For every k this constant is best possible (complete graphs) | `inv_le_of_meet_bound`, `complete_sum_meetTime` |
| Proposition 4.3 | One walk starts at a, the other from π. They meet in mean time F(a) ≤ τ₀/2 + ¼·Σ_{x,y} π(x)π(y)·\|E_x H_a − E_y H_a\| < τ₀ | `oneSided_meetTime_le` |
| | One walk starts from a law μ with Σ_x μ(x)(E_π H_z − E_x H_z) ≥ −t for all z, the other from π. They meet in mean time at most (τ₀ + t)/2 | `sum_oneSided_meetTime_le` |
| | The constant 1 in front of τ₀ is best possible (two places) | `one_le_of_oneSided_bound`, `twoStates_oneSided` |
| Proposition 4.4 | Two walks from any two places meet in mean time at most (3/2)·τ₀ | `meetTime_pair_le` |
| | No constant below 1 is possible here | `one_le_of_pair_bound` |
| Micchelli and Willoughby 1979, Theorem 3.2, used for Proposition 4.4 | A symmetric matrix A with entries ≥ 0 has the eigenvalues θ₀ ≤ θ₁ ≤ … . Then (A − θ₀)(A − θ₁)…(A − θ_{k−1}) has no negative entry, for every k | `MicchelliWilloughby.micchelli_willoughby` (without `Coal.`) |

All three bounds of Theorem 1.2 hold from any types at the start, not only when all are different. If a chain is not irreducible, t_com and τ₀ are infinite and the bounds are empty.

Checks of the definitions:

| Statement | In Lean (`Coal.`) |
|---|---|
| For an irreducible chain the mean hitting times of the process are the unique solution of the first-step equations | `meanHit_walk` |
| t_com, τ₀ and E C are finite for an irreducible chain, and a finite τ₀ needs an irreducible chain | `commuteTime_lt_top`, `kemenyTime_lt_top`, `mergeTime_lt_top`, `irreducible_of_kemeny` |
| τ₀ is also the mean time from **any** fixed place to a π-random place | `kemenyTime_eq` |
| Continuous and discrete time give the same mean times, up to the length of a step | `meanHit_eq_unif` |
| The time at which the process first enters a set is a measurable function, so its mean makes sense | `aemeasurable_hit` |
| Two walkers that merge when they meet, and two independent walks that go on, have the same mean meeting time | `mergeTime_pair` |

## What is not covered

- Theorem 3.1 (chains that are not reversible), and the examples at the end of Section 3.
- In Proposition 4.1 the case of equality, and that ν is the law of the meeting place. The identity itself is proved with ν given by a formula (`Rev.IsMeet.E_density_far`).
- The remark after Proposition 4.4 on strong stationary times.
- Proposition 5.1 (the barbell, a lower bound for death–birth updating).
- The propositions of Section 7, and Theorem 8.1 (the limit law on double stars).
- Walks in discrete time, except for the two update rules on graphs. Infinite chains.
- What the paper quotes from other papers for comparison.

## Do the Lean statements say what the paper says?

Claude and Gemini compared them. To judge for yourself, these files are enough:

1. `Coal/Reversible.lean`, the structure `Rev`: a finite reversible chain, that is π > 0 with sum 1, rates q ≥ 0, and π(x)q(x,y) = π(y)q(y,x).
2. `Coal/Theorem.lean`, first 50 lines: `walkRate` (one walker), `mergeRate` (merging walkers, the state is the set of occupied places), `kemenyTime`, `mergeTime`.
3. `Coal/Voter.lean`, first 50 lines: `voterRate`, `Consensus`, `consensusTime`, `hitTime`, `commuteTime`.
4. `Coal/Updating.lean`, first 30 lines: `deathBirth`, `birthDeath`. `Coal/Steps.lean`, first 40 lines: `meanSteps`.
5. `Coal/Process.lean`, first 60 lines: `ctmc`, a chain in continuous time built from its jumps and independent exponential waiting times; `StateAt`, `hit`, `meanHit`.
6. `Coal/Chain.lean`, first 40 lines: the law of the sequence of visited states, from Mathlib's Ionescu-Tulcea theorem.
7. `Coal/FirstMeeting.lean`, lines 16 to 30, for Propositions 4.2 to 4.4: `walksRate` (independent walks, `x i` is the place of the walk i), `Met` (two of them are at the same place), `meetTime`. Two walks from a and y are written `![a, y]`.

For Proposition 4.1 two walks from x and y are the merging walkers that start from the set {x, y}. Their mean meeting time is `mergeTime C {x, y}`, the same number as `meetTime C ![x, y]` (`mergeTime_pair`).

The rest is proof. PROOF.md says which file holds which step.

## How it was checked

- Build from a fresh copy: `logs/fresh-build.txt`.
- `#print axioms` on 41 theorems: `logs/axioms.txt`.
- A second checker, [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust, separate from Lean's kernel), accepted the theorems and everything they rest on, 54,813 declarations, with only the three standard axioms allowed: `logs/nanoda.txt`. It also printed the definitions and statements it checked: `logs/nanoda-statements.txt`. As a control, the same file is refused when one of the three axioms is not allowed: `logs/nanoda-control.txt`.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
lake env lean Coal/AxiomReport.lean
```

## Credit

The paper has the full references, and says who found which proof and how AI models were used.

- Roberto Oliveira, *On the coalescence time of reversible random walks* (Trans. AMS 2012), proved that E C is at most a constant times t_hit, which answered a question of Aldous and Fill. The proof of Theorem 1.3 uses two ideas from that paper.
- Scott Schubr (Zenodo, December 2026) deduced from it that both graph times are O(N⁴), and has the estimate of resistances behind the bound (9/4)N⁴ with a larger constant. Coppersmith, Feige and Shearer (1996) found the constant 4/27 for commute times.
- Aldous and Fill proved Proposition 4.4 with an absolute constant and asked for a small one (Section 14.2 of their book).
- Micchelli and Willoughby (Linear Algebra Appl. 23, 1979) have the theorem on symmetric matrices.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
