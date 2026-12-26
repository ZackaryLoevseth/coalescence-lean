# Lean proofs for "The mean coalescence time of reversible random walks is less than the maximal commute time"

The paper: https://hexagonmath.org/2612.06349. The numbers of theorems below are those of its version 2.

Everything here is proved in Lean 4 with Mathlib, for the random processes themselves: walkers in continuous time with independent exponential waiting times that merge when they meet, the voter model, and the two update rules on graphs. There is no `sorry` in any proof and no extra hypothesis, and the only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## Where to start

- [Challenge.lean](Challenge.lean) has all definitions and the 14 main statements, without proofs. It needs only Mathlib and has 300 lines. Whether the Lean statements say what the paper says can be judged from this file alone.
- [Solution.lean](Solution.lean) proves the same 14 statements from the library in `Coal/`.
- [PROOF.md](PROOF.md) has the proofs written out for a reader, and says which file holds which step.
- [formalization.yaml](formalization.yaml) has the sources, other Lean work on the subject, the differences between the paper and the Lean statements, and how AI was used.

`Challenge.lean` contains the word `sorry` 14 times, because its statements have no proofs on purpose. Lean's own tool `lake comparator` checks that `Solution.lean` proves exactly these statements with exactly these definitions.

## What is proved

A walk moves on a finite set V, jumping from x to y at rate q(x,y), reversible with respect to π. C is the time until merging walkers, one at each place at the start, have become one walker. t_com is the largest mean round trip between two places, t_hit the largest mean hitting time, τ₀ is Kemeny's constant (the mean time from a π-random place to an independent π-random place).

| Paper | Statement | In `Challenge.lean` | In the library |
|---|---|---|---|
| Theorem 1.1 | E C ≤ (1 − (2/3)·Σπ³)·t_com, from every starting set | `theorem_1_1` | `mergeTime_le_commuteTime` |
| | The right side is less than t_com, and t_com ≤ 2·t_hit | `theorem_1_1` | `factor_mul_commuteTime_lt`, `commuteTime_le_hitTime` |
| After Theorem 1.1 | On the complete graph E C = (n − 1)²/n, t_hit = n − 1, t_com = 2(n − 1) | `complete_graph` | `complete_mergeTime`, `complete_maxHit`, `complete_commuteTime` |
| | So no constant below 1 is possible in front of t_hit, and none below 1/2 in front of t_com | `theorem_1_1_constants` | `one_le_of_bound`, `half_le_of_bound` |
| Section 1, duality | E C is the mean time to consensus in the voter model with all opinions different | `voter_duality` | `mergeTime_eq_consensusTime` |
| Remark 2.3 | The bound for the voter model from any opinions at the start | `remark_2_3` | `consensusTime_le` |
| Theorem 1.2 | Death–birth updating: fewer than (4/27)N⁴ + 3N³ steps on average | `theorem_1_2` | `deathBirth_lt` |
| | Birth–death updating: fewer than (9/4)N⁴ | `theorem_1_2` | `birthDeath_lt` |
| | Birth–death updating: fewer than (1/4 + 9N^(−1/3) + 9N^(−2/3))·N⁴ | `theorem_1_2` | `birthDeath_lt_quarter` |
| Theorem 1.3 | E C ≤ 50·τ₀, from every starting set | `theorem_1_3` | `mergeTime_le` |
| Proposition 4.2 | k ≥ 2 independent walks start from π. The first meeting of any two of them takes mean time at most τ₀/(k(k − 1)). For k = 2 this is the inequality in Proposition 4.1 | `proposition_4_2` | `sum_meetTime_le` |
| | For every k this constant is best possible (complete graphs) | `proposition_4_2_constant` | `inv_le_of_meet_bound` |
| Proposition 4.3 | One walk starts at a, the other from π. They meet in mean time F(a) ≤ τ₀/2 + ¼·Σ_{x,y} π(x)π(y)·\|E_x H_a − E_y H_a\| < τ₀ | `proposition_4_3` | `oneSided_meetTime_le` |
| | One walk starts from a law μ with Σ_x μ(x)(E_π H_z − E_x H_z) ≥ −t for all z, the other from π. They meet in mean time at most (τ₀ + t)/2 | `proposition_4_3_general` | `sum_oneSided_meetTime_le` |
| | The constant 1 in front of τ₀ is best possible (two places) | `proposition_4_3_constant` | `one_le_of_oneSided_bound` |
| Proposition 4.4 | Two walks from any two places meet in mean time at most (3/2)·τ₀ | `proposition_4_4` | `meetTime_pair_le` |
| | No constant below 1 is possible here | `proposition_4_4_constant` | `one_le_of_pair_bound` |
| Micchelli and Willoughby 1979, Theorem 3.2, used for Proposition 4.4 | A symmetric matrix A with entries ≥ 0 has the eigenvalues θ₀ ≤ θ₁ ≤ … . Then (A − θ₀)(A − θ₁)…(A − θ_{k−1}) has no negative entry, for every k | | `MicchelliWilloughby.micchelli_willoughby` |

The names in the last two columns begin with `Coal.`, except the last one. All three bounds of Theorem 1.2 hold from any types at the start, not only when all are different. If a chain is not irreducible, t_com and τ₀ are infinite and the bounds are empty.

Checks of the definitions, in the library:

| Statement | Name (`Coal.`) |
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

## How it was checked

- Build from a fresh copy: `logs/fresh-build.txt`.
- `lake comparator` compared `Solution.lean` with `Challenge.lean`. Lean's kernel and two independent checkers, nanoda and con-ron, accepted the proofs with only the three standard axioms allowed: `logs/comparator.txt`.
- As a control, the same check refused six copies of `Challenge.lean` with one changed constant, hypothesis or definition each, and a proof that doesn't fit its statement: `logs/controls.txt`.
- `#print axioms` on the 14 statements and 41 theorems of the library: `logs/axioms.txt`.
- [nanoda](https://github.com/ammkrn/nanoda_lib) also accepted all 55 of them, with everything they rest on: `logs/nanoda.txt`.
- Claude and Gemini compared the Lean statements with those of the paper and found no difference in content except the ones listed in `formalization.yaml`. No person has done this line by line.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
scripts/print-axioms.sh
scripts/verify-comparator.sh
```

The last script needs Linux and `bubblewrap`. It comes from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache 2.0).

## Credit

The paper has the full references, and says who found which proof and how AI models were used.

- Roberto Oliveira, *On the coalescence time of reversible random walks* (Trans. AMS 2012), proved that E C is at most a constant times t_hit, which answered a question of Aldous and Fill. The proof of Theorem 1.3 uses two ideas from that paper.
- Scott Schubr (Zenodo, December 2026) deduced from it that both graph times are O(N⁴), and has the estimate of resistances behind the bound (9/4)N⁴ with a larger constant. Coppersmith, Feige and Shearer (1996) found the constant 4/27 for commute times.
- Aldous and Fill proved Proposition 4.4 with an absolute constant and asked for a small one (Section 14.2 of their book).
- Micchelli and Willoughby (Linear Algebra Appl. 23, 1979) have the theorem on symmetric matrices.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
