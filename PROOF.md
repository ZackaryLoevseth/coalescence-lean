# The proofs that the Lean files check, written for a reader

The names in brackets are the Lean theorems. The definitions and the main statements are in [Challenge.lean](Challenge.lean).

## Setting

V is a finite set with n places. A walk jumps from x to y at rate q(x,y) ≥ 0, and π(x)q(x,y) = π(y)q(y,x) for a probability law π > 0. Write ⟨f⟩ = Σ π(x)f(x), and

- Lf(x) = Σ_y q(x,y)(f(x) − f(y)), minus the generator. It is symmetric: ⟨f·Lg⟩ = ⟨g·Lf⟩, ⟨f·Lf⟩ ≥ 0, ⟨Lf⟩ = 0;
- m(x,z), the mean time to go from x to z. Then L m(·,z) = 1 away from z, and since ⟨L m(·,z)⟩ = 0, **L m(·,z) = 1 − 1_z/π(z)** everywhere [`IsHit.L_eq`]. So ⟨f·L m(·,z)⟩ = ⟨f⟩ − f(z) for every f [`IsHit.form_eq`];
- a(z) = Σ_x π(x)m(x,z), and τ₀ = Σ_z π(z)a(z), Kemeny's constant. It is also Σ_z π(z)m(x,z) for each x [`IsHit.kemeny_eq`].

Merging walkers start at the places of a set A, one at each, move independently, and merge when they meet. In the voter model each place holds an opinion, and v takes the opinion of y at rate q(v,y).

## 1. The commute-time bound (Theorem 1.1)

Let T be the largest value of m(x,y) + m(y,x).

**The potential** [`Potential.lean`]. Fix one opinion. Let B be the set of places that do *not* hold it, q = π(B), p = 1 − q, and W = Σ_{x,y∈B} π(x)π(y)m(x,y). Put

Φ(B) = ½(Σ_{x∈B} π(x)a(x) − W/q) − T·q·ln q,  Φ(∅) = 0.

This is the potential Ψ of the paper. The first part is an electrical energy divided by 2q, the second an entropy.

**One place changes** [`pot_insert`, `pot_erase`]. Let R_v = Σ_{x∈B} π(x)(m(x,v) + m(v,x)) and s(v) = a(v)/2 + (W − qR_v)/(2q²) − T(1 + ln q). Then Φ grows by at most π(v)s(v) if v joins B, and by at most −π(v)s(v) if v leaves B.

*Proof.* W changes by ±π(v)R_v. With q′ the new mass and Z = qR_v − W, the claim is

(Z/2)·(q′ − q)²/(q′q²) ≤ T·(q′ ln q′ − q ln q − (q′ − q)(1 + ln q)).

The right side is T times the distance between a convex function and its tangent. The inequality holds as soon as Z ≤ T·min(q,q′)² [`curve`]. If v joins, Z ≤ qR_v ≤ q²T. If v leaves, R_v ≤ (q − π(v))T because the term x = v is 0, and W ≥ π(v)R_v, so Z ≤ (q − π(v))R_v ≤ q′²T. ∎

**The slope is a voltage** [`L_volt`, `slope_eq`]. Let ψ(x) = −Σ_{y∈B} π(y)m(x,y). Then Lψ = 1_B − q. Reversibility gives a(x) − m(v,x) = a(v) − m(x,v) [`far_sub`], and with it s(v) = ψ(v)/q + a constant that does not depend on v.

**The drift** [`pot_drift`]. By the last two steps the mean rate of change of Φ is at most

Σ_{v∉B, y∈B} π(v)q(v,y)(s(v) − s(y)) = −Σ_{y∈B} π(y)Ls(y) = −(1/q)·Σ_{y∈B} π(y)(1 − q) = −p.

**All opinions together** [`total_drift`]. The masses p of the opinions add up to 1. So the sum of the potentials of all opinions decreases at rate at least 1 until all places agree, and the mean time to consensus is at most this sum at the start.

**At the start** [`energy_le`, `pot_le`]. The energy qΣ_{x∈B} π(x)a(x) − W is at most p²q²T, since it belongs to a charge pq that moves from one probability law to another. So Φ ≤ T·(p²(1 − p)/2 − (1 − p)ln(1 − p)) ≤ (p − (2/3)p³)·T. Summing over the opinions gives the theorem for the voter model, for all opinions at the start [`consensusTime_le`].

**From opinions to walkers** [`Steps.lean`, `Dual.lean`]. Replace continuous time by steps of a small length δ; mean times do not change, up to the factor δ [`meanHit_eq_unif`]. In a step the map g that sends v to y and fixes the other places is chosen with probability δq(v,y), and otherwise g is the identity. The voter model turns the opinions ξ into ξ∘g. The merging walkers turn the positions M into g∘M. After k steps the maps are g₁∘…∘g_k and g_k∘…∘g₁, and these have the same law. So "not all equal after k steps" has the same probability for both, for every k [`after_eq_ahead`, `mergeTime_eq_consensusTime`]. More walkers at the start are more walkers at every later time, so the theorem holds from every starting set [`mergeTime_le_univ`, `mergeTime_le_commuteTime`].

**The complete graph** [`Lower.lean`]. If k walkers are left, the next merger comes at rate k(k − 1)/(n − 1), so the mean time from k walkers is (n − 1)(1 − 1/k). In Lean this function satisfies the first-step equation with equality, and it is then both an upper bound [`meanHit_le`] and a lower bound [`le_meanHit`]. With m(x,y) = n − 1 this gives E C/t_com = ½(1 − 1/n) and E C/t_hit = 1 − 1/n.

## 2. Voter models on graphs (Theorem 1.2)

G is a connected graph with N ≥ 2 vertices and degrees d(x). Let all vertices act at rate 1. Then death–birth updating is the voter model with q(x,y) = 1/d(x) for neighbours, birth–death updating the one with q(x,y) = 1/d(y), and the mean number of steps is N times the mean time [`deathBirth_eq`, `birthDeath_eq`, `steps_eq`]. With Section 1 it is less than N·T.

**Round trips** [`Graph.lean`]. r(x,y) = m(x,y) + m(y,x) is a metric, and π(x)q(x,y)·r(x,y) ≤ 1 [`hit_triangle`, `trip_edge`]. So a round trip along a path costs at most the sum of 1/(π(x)q(x,y)) over its edges. This is d(x)d(y)·S with S = Σ1/d ≤ N for birth–death, and Σd for each edge for death–birth.

A vertex has at most three neighbours on a shortest path, since otherwise there would be a shorter one [`card_adj_geodesic`].

**Death–birth.** For a shortest path with l edges and k = N − l − 1 vertices outside, Σd ≤ k(k + 2) + 3k + 2(l + 1). So T ≤ l·Σd ≤ l(N − l)² + 3N² ≤ (4/27)N³ + 3N² [`deathBirth_lt`].

**Birth–death, all N.** The degrees on a shortest path add up to at most 3N, and Σa_i a_{i+1} ≤ ¼(Σa_i)². So T ≤ S·(9/4)N² [`birthDeath_lt`].

**Birth–death, large N** [`Links.lean`]. Version 1 of the paper has another proof here, with a larger error. Let ρ = r/S. For neighbours ρ(x,y) ≤ d(x)d(y). If u and w have k common neighbours, then k·ρ(u,w) ≤ N(d(u) + d(w)), because there are k detours in parallel, each of resistance at most N(d(u) + d(w)) [`trip_common`].

Let t = N^{1/3}. Call two vertices *linked* if they have at least t common neighbours, and take a shortest path v₀, …, v_l from x to y in the graph G′ with an extra edge between any two linked vertices. Again each vertex has at most three neighbours on it, so the degrees on it add up to at most 3N. Two vertices that are not consecutive on it are not linked. Call a vertex of the path *large* if its degree is at least t². There are at most 3t large ones.

- A step between linked vertices costs at most N(d + d′)/t = t²(d + d′). A step along an edge with an end that is not large costs at most dd′ ≤ t²(d + d′). All these steps together cost at most t²·6N = 6t⁵.
- The other steps join large vertices that are not linked. Consecutive linked vertices form groups. Take a vertex of largest degree w_j in each group with a large vertex. The other steps lead from one group to the next, so together they cost at most Σw_j w_{j+1} ≤ ¼(Σw_j)² [`groups`]. Two chosen vertices are not linked, so they share fewer than t neighbours, and none if they are more than two steps apart. So Σw_j ≤ N + 2·t·3t = t³ + 6t² [`sum_card_overlap`].

Together ρ(x,y) ≤ 6t⁵ + ¼(t³ + 6t²)² = t⁶/4 + 9t⁵ + 9t⁴ [`route`], and T ≤ N·N²·(1/4 + 9N^{−1/3} + 9N^{−2/3}) [`birthDeath_lt_quarter`].

## 3. First meetings (Propositions 4.1 to 4.4)

Let M(x,y) be the mean time until independent walks from x and y meet. It is symmetric, 0 on the diagonal, and L M(·,y)(x) + L M(x,·)(y) = 1 for x ≠ y [`isMeet`]. Let F(x) = Σ_y π(y)M(x,y). In the files the two walks are first the merging walkers from the set {x, y}. Two walks that go on after they have met have the same M, because these equations have only one solution [`mergeTime_pair`].

Let G(x,y) = a(y) − m(x,y). It is symmetric [`IsHit.green_symm`], ⟨G(·,y)⟩ = 0, G(y,y) = a(y), and L G(·,y) = 1_y/π(y) − 1. So ⟨f·L G(·,y)⟩ = f(y) − ⟨f⟩ for every f [`IsHit.form_green`].

**Both walks start from π (Proposition 4.1).** ⟨F⟩ ≤ τ₀/2 [`IsMeet.mean_le`, `mean_mergeTime_le`].

*Proof.* For each y apply ⟨f·Lf⟩ ≥ 0 to f = M(·,y) − ½m(·,y). Since ⟨M(·,y)·L m(·,y)⟩ = ⟨M(·,y)⟩ − M(y,y) = F(y) and ⟨m(·,y)·L m(·,y)⟩ = a(y), this says 0 ≤ ⟨M(·,y)·L M(·,y)⟩ − F(y) + a(y)/4. Now average over y. By symmetry the first term gives half of Σ π(x)π(y)M(x,y)·(L M(·,y)(x) + L M(x,·)(y)) = ⟨F⟩. So 0 ≤ ½⟨F⟩ − ⟨F⟩ + τ₀/4. ∎

**k walks start from π (Proposition 4.2).** For k ≥ 2 the first meeting of any two of them takes mean time at most τ₀/(k(k − 1)) [`sum_meetTime_le`].

*Proof* [`FirstMeeting.lean`]. Let u(x) be this mean time for walks from the places x = (x_1, …, x_k), and let 𝓛 = L_1 + … + L_k, where L_i is L acting on x_i. So u = 0 where two of the places are equal, and 𝓛u = 1 elsewhere [`isFirst`]. Put N = k(k − 1), S(x) = Σ_{i≠j} 1{x_i = x_j}/π(x_i) and Φ(x) = (1/2N)·Σ_{i≠j} G(x_i,x_j). Then 𝓛Φ = S/N − 1 [`IsHit.sum_PL_pairs`]. Hence w = u + Φ satisfies 𝓛w = 0 where no two places are equal, and w = Φ elsewhere. Now let ⟨·⟩ be the mean over independent π-random places. Since uS = 0 and ⟨Φ⟩ = 0,

0 ≤ ⟨w·𝓛w⟩ = ⟨Φ·𝓛w⟩ = ⟨w·𝓛Φ⟩ = ⟨Φ·S⟩/N − ⟨u⟩.

For i ≠ j the mean of Φ·1{x_i = x_j}/π(x_i) is the mean of Φ when the walks i and j are at the same π-random place. Only the terms G(x_i,x_j) and G(x_j,x_i) of Φ have a mean other than 0, and together they give ⟨a⟩/N = τ₀/N. There are N ordered pairs, so ⟨Φ·S⟩ = τ₀. ∎ [`IsFirst.mean_le`]

**One walk starts from a law μ, the other from π (Proposition 4.3).** Let γ(z) = Σ_x μ(x)G(x,z). Then ⟨γ⟩ = 0, Lγ = μ/π − 1, and

(∗) Σ_x μ(x)F(x) ≤ τ₀/2 − ½·Σ_{x,y} π(x)π(y)·min(γ(x), γ(y)) [`IsMeet.sum_oneSided_le`].

*Proof* [`OneWalk.lean`]. Let ν(x) = π(x)·(1 + 2Σ_y q(x,y)M(y,x)) ≥ 0. Averaging the equation of M over y gives LF = 1 − ν, where the diagonal is responsible for ν, and hence ⟨ν⟩ = 1. (π(x)ν(x) is the probability that two walks from π meet at x.) So Σμ(x)F(x) − ⟨F⟩ = ⟨F·Lγ⟩ = ⟨γ·LF⟩ = −⟨νγ⟩.

For functions f, h of two places let D(f,h) = Σ_y π(y)·⟨f(·,y)·L h(·,y)⟩. Let w = M + ½G. Then L w(·,y)(x) + L w(x,·)(y) is 0 for x ≠ y and (1 − ν(x))/π(x) for x = y [`IsMeet.L_add_green`], so 2D(f,w) = Σ_x π(x)(1 − ν(x))f(x,x) for every symmetric f [`IsMeet.form_add_green`]. Three choices of f:

- f = G gives the identity ⟨ν·a⟩ = 2⟨F⟩ of Proposition 4.1 [`IsMeet.E_density_far`];
- f = w gives 2D(w,w) = ½(τ₀ − ⟨ν·a⟩) = τ₀/2 − ⟨F⟩;
- f(x,y) = min(γ(x), γ(y)) gives 2D(f,w) = −⟨νγ⟩.

For the last f, Σμ(x)F(x) = ⟨F⟩ − ⟨νγ⟩ = τ₀/2 − 2D(w,w) + 2D(f,w) ≤ τ₀/2 + ½D(f,f), because D(w − ½f, w − ½f) ≥ 0. It remains to bound D(f,f). Let γ_c = min(γ, c). Between two places the increments of γ_c and of γ − γ_c never have opposite signs, so ⟨γ_c·Lγ_c⟩ ≤ ⟨γ_c·Lγ⟩ = Σμ(x)γ_c(x) − ⟨γ_c⟩ ≤ c − ⟨γ_c⟩ [`form_cut_le`]. Take c = γ(y) and average over y: D(f,f) ≤ −Σ π(x)π(y)·min(γ(x), γ(y)). ∎

What follows from (∗):

- If γ ≥ −t everywhere, then Σμ(x)F(x) ≤ (τ₀ + t)/2 [`IsMeet.sum_oneSided_le'`, `sum_oneSided_meetTime_le`].
- For a walk from one place a we have γ = G(·,a). With min(u,v) = ½(u + v − |u − v|) and ⟨γ⟩ = 0 this is F(a) ≤ τ₀/2 + ¼·Σ π(x)π(y)·|m(x,a) − m(y,a)|.
- This is less than τ₀. For G ≥ −τ₀, since m(x,z) ≤ τ₀ + a(z), and so |G(x,a) − G(y,a)| ≤ G(x,a) + G(y,a) + 2τ₀. The right side has the mean 2τ₀, and for x = y = a the inequality is strict [`IsHit.E_abs_lt`, `oneSided_meetTime_le`].

**Any two places (Proposition 4.4).** M(x,y) ≤ (3/2)·τ₀ [`meetTime_pair_le`].

*The ladder* [`IsHit.exists_ladder`]. Let 0 < λ_1 ≤ … ≤ λ_{n−1} be the eigenvalues of L other than 0. For each x let μ_k be the row with index x of the product (1 − L/λ_{k+1})(1 − L/λ_{k+2})…(1 − L/λ_{n−1}). These are probability laws with μ_0 = π, with μ_{n−1} = 1_x, and with

Σ_u μ_k(u)Lf(u) = λ_k·(Σ_u μ_k(u)f(u) − Σ_u μ_{k−1}(u)f(u)) for every f.

The entries are ≥ 0 by the theorem of Micchelli and Willoughby (below) for the symmetric matrix with the entries −√π(x)·L(x,y)/√π(y), which are ≥ 0 off the diagonal. The sums are 1 because L1 = 0. The product of all factors turns Lf into 0 for every f; with f = G(·,u) this says μ_0(u)/π(u) − 1 = 0. And Σ_k 1/λ_k = τ₀: the numbers 1/λ_k are the eigenvalues other than 0 of the symmetric matrix √π(x)·G(x,y)·√π(y), and its trace is Σπ(x)a(x).

*Down the ladder* [`AnyTwo.lean`]. Let t_k = Σ_{j≤k} 1/λ_j and γ_k(z) = Σ_u μ_k(u)G(u,z). With f = G(·,z) the last display gives γ_k(z) − γ_{k−1}(z) = (μ_k(z)/π(z) − 1)/λ_k ≥ −1/λ_k. Since γ_0 = 0, γ_k ≥ −t_k [`Ladder.neg_le_level`]. Let A(k,l) be the mean meeting time of a walk with the law μ_k that belongs to x and a walk with the law μ_l that belongs to y. By induction on k + l,

A(k,l) ≤ ½(t_k + t_l + τ₀) [`Ladder.meetAt_le`].

If k = 0 or l = 0, one of the walks starts from π, and this is Proposition 4.3. Otherwise L M(·,v)(u) + L M(u,·)(v) ≤ 1 for all u and v gives λ_k(A(k,l) − A(k−1,l)) + λ_l(A(k,l) − A(k,l−1)) ≤ 1, and the bounds for A(k−1,l) and A(k,l−1) give the claim. For k = l = n − 1 it says M(x,y) ≤ ½(τ₀ + τ₀ + τ₀). ∎

**The theorem of Micchelli and Willoughby** [`MicchelliWilloughby.lean`]. Let A be a real symmetric matrix of size n with entries ≥ 0 off the diagonal and with eigenvalues θ_0 ≤ … ≤ θ_{n−1}. Then (A − θ_0)(A − θ_1)…(A − θ_{k−1}) has no negative entry, for every k ≤ n [`nonneg`; `micchelli_willoughby` is the statement of 1979].

*Proof.* By induction on n. Fix a column v. Let B be A without row and column v, let ν_0 ≤ … ≤ ν_{n−2} be its eigenvalues, and let b be the column v of A without the entry on the diagonal.

- *Interlacing:* ν_i ≤ θ_{i+1} [`interlace`]. Among the combinations of the first i + 2 eigenvectors of A there is one, y ≠ 0, that is 0 at v and orthogonal to the first i eigenvectors of B, since these are only i + 1 conditions. So ν_i|y|² ≤ ⟨y,By⟩ = ⟨y,Ay⟩ ≤ θ_{i+1}|y|².
- *Divided differences:* for a polynomial f let f[z_0,…,z_r] be the coefficient of X^r in the remainder of f modulo (X − z_0)…(X − z_r) [`dd`]. Let c_x be the entry (x,v) of the adjugate of X − A. Then the entry (x,v) of (A − θ_0)…(A − θ_{k−1}) is c_x[θ_k,…,θ_{n−1}] [`aeval_apply_eq`].
- *The column:* c_v = Π_i (X − ν_i), and for y ≠ v, c_y = Σ_j Π_{i>j}(X − ν_i)·b_j(y) with b_j = (B − ν_0)…(B − ν_{j−1})b [`adjCol_self`, `adjCol_succAbove`]. By the induction hypothesis b_j ≥ 0.
- *Signs:* Π_{j≤i≤n−2}(X − ν_i) has a divided difference ≥ 0 at θ_k,…,θ_{n−1}, for every j and k. This follows from the rule ((X − ν)f)[z_0,…,z_r] = (z_r − ν)·f[z_0,…,z_r] + f[z_0,…,z_{r−1}] and from ν_i ≤ θ_{i+1} [`dd_nonneg`]. ∎

**The constants can't be improved** [`BestPossible.lean`].

- *Two places.* Let π = (1 − p, p), and let the walk jump to the other place at a rate equal to the mass of that place. Then τ₀ = 1, and two walks in different places meet at the first jump of either, after mean time 1. So no constant below 1 is possible in Proposition 4.4 [`one_le_of_pair_bound`]. The walk from the first place meets a walk from π after mean time p·τ₀ [`twoStates_oneSided`], and p can be as close to 1 as we like, so the same holds in Proposition 4.3 [`one_le_of_oneSided_bound`].
- *The complete graph with n vertices.* From k different places the first meeting comes after mean time (n − 1)/(k(k − 1)) [`complete_meetTime`]. The walks from π start in different places with probability n(n − 1)…(n − k + 1)/n^k [`complete_sum_meetTime`], and τ₀ = (n − 1)²/n [`complete_kemenyTime`]. For large n the two sides of Proposition 4.2 have a ratio that tends to 1 [`inv_le_of_meet_bound`].

**Weaker bounds with shorter proofs** [`TwoWalks.lean`].

- F(z) ≤ ⟨F⟩ + τ₀ ≤ (3/2)·τ₀ [`IsMeet.oneSided_le`, `oneSided_mergeTime_le`]. As above ⟨F⟩ − F(z) = ⟨F·L m(·,z)⟩ = ⟨m(·,z)·LF⟩ = a(z) − ⟨m(·,z)·ν⟩. Averaging m(x,z) ≤ m(x,w) + m(w,z) over w gives m(x,z) ≤ τ₀ + a(z), so ⟨m(·,z)·ν⟩ ≤ τ₀ + a(z).
- M(x,y) ≤ F(x) + F(y) ≤ 3τ₀ [`mergeTime_pair_le`]. For M(x,y) ≤ M(x,z) + M(z,y) for every z: start merging walkers from x, y and z; once z has met both, all three are one [`mergeTime_triangle`; in Lean this is the same comparison of products of random maps as in Section 1]. Average over z.

## 4. Which file holds what

| File | Content |
|---|---|
| `Definitions` | every definition that the main statements need; `Challenge.lean` has a copy |
| `Chain`, `Process` | trajectories of a chain, continuous time, mean times of entry |
| `Theorem`, `Finite` | walkers, merging walkers, first-step equations, irreducible chains; the bound with τ₀ |
| `Reversible` | L, mean hitting times, point evaluation |
| `Potential`, `Voter`, `Steps`, `Dual`, `Commute` | Section 1 |
| `Lower` | lower bounds for mean times, the complete graph |
| `Graph`, `Updating`, `Links` | Section 2 |
| `TwoWalks` | Section 3: Proposition 4.1 and the weaker bounds |
| `FirstMeeting` | Section 3: k independent walks, Proposition 4.2 |
| `OneWalk` | Section 3: Proposition 4.3 |
| `AnyTwo`, `Spectral`, `MicchelliWilloughby` | Section 3: Proposition 4.4 |
| `Meeting` | Section 3: Propositions 4.3 and 4.4 for walks that go on after they have met |
| `BestPossible` | Section 3: the constants can't be improved |
| `Green`, `Levels`, `Schedule`, `Survival`, `Product`, `Target`, `Compare`, `Groups`, `Main` | Section 5 |

## 5. Kemeny's constant (Theorem 1.3)

τ(A) is the mean time until merging walkers from the places of A have become one, and K = τ₀.

**Theorem.** τ(A) ≤ 50·K for every A ⊂ V.

If K = ∞ there is nothing to prove, and K = 0 only if V has one point. Multiplying all rates by K divides both sides by K, so let K = 1. Write 𝓔(f,g) = ⟨f·Lg⟩ = ½ Σ_{x,y} π(x)q(x,y)(f(x) − f(y))(g(x) − g(y)).

### 5.1 Values at a point

Let g = m(·,z). Then Lg = 1 away from z, and ⟨Lg⟩ = 0, so Lg = 1 − 1_z/π(z). Hence 𝓔(f,g) = ⟨f⟩ − f(z) for every f, and 𝓔(g,g) = a(z). By Cauchy–Schwarz

(1) (f(z) − ⟨f⟩)² ≤ a(z)·𝓔(f,f),  and, averaging over z,  (2) ⟨f²⟩ − ⟨f⟩² ≤ 𝓔(f,f).

Put h = 1 + a. Then h ≥ 1 and ⟨h⟩ = 2, and

(3) if f(z) = 0, then ⟨f²⟩ ≤ h(z)·𝓔(f,f);

(4) f(z)² ≤ (h(z) − 1 + 2/b)·(𝓔(f,f) + b⟨f²/h⟩) for every b > 0.

For (3) add (1) and (2). For (4), ⟨f⟩² ≤ ⟨h⟩⟨f²/h⟩ = 2⟨f²/h⟩, so |f(z)| ≤ √a(z)·√𝓔(f,f) + √(2/b)·√(b⟨f²/h⟩), and Cauchy–Schwarz again. [`IsHit.eval`, `IsHit.var_le`, `Good`]

By (3), a stationary walker avoids a fixed place z for time t with probability at most e^{−t/h(z)}. So b stationary "hunters" act on a walker at z at least like killing at rate b/h(z). Section 5.5 makes this precise for a walker that moves.

### 5.2 Killing at rate b/h

Let D_b f = Lf + b·f/h.

- **Minimum principle.** If D_b f ≥ 0 then f ≥ 0: at a minimum point of f, Lf ≤ 0. So D_b has an inverse R_b, and R_b g(x) = Σ_y π(y)ρ_b(x,y)g(y) with a kernel that is symmetric and ≥ 0. The same principle gives ρ_b(x,y) ≤ ρ_b(y,y).
- **Kernel bound.** For f = ρ_b(·,z) we have 𝓔(f,f) + b⟨f²/h⟩ = ⟨f·D_b f⟩ = f(z). With (4), f(z) ≤ h(z) − 1 + 2/b. Hence

(5) ρ_b(x,y) ≤ min(h(x), h(y)) − 1 + 2/b, and in particular ρ_2(x,y) ≤ min(h(x), h(y)).

- **One hunter.** v = R_1 1 satisfies 1 ≤ v ≤ 3: D_1 1 = 1/h ≤ 1 = D_1 v, and v ≤ ⟨h⟩ + 1 = 3 by (5). [`Green.lean`]

### 5.3 Levels

Let lev(x) = ⌊log₂ h(x)⌋ and d_j = ½⟨h·(5/7)^{|lev − j|}⟩ for j = 0, 1, 2, …. Then

- 0 < d_j ≤ 1, d_0 ≥ ½, neighbours differ by a factor of at most 7/5, and Σ_j d_j ≤ 6;

(6) 2^j·π(h ≥ 2^j) ≤ 2d_j;

(7) 2^j·Σ π(x)π(y)·min(h(x), h(y)) ≤ 4d_j², the sum over pairs with h(x) ≥ 2^j and h(y) ≥ 2^j;

(8) ½⟨h·1{lev = j}⟩ ≤ d_j.

For Σ d_j: Σ_j (5/7)^{|i−j|} ≤ 6 and ⟨h⟩ = 2. For (7): if lev(x) = j + k ≤ lev(y) = j + l, then 2^j ≤ h(y)·2^{−l} ≤ h(y)·(25/49)^l ≤ h(y)·(5/7)^{k+l}. [`Levels.lean`]

### 5.4 The schedule

Group 0 is one walker, b_0 = 1. Group j ≥ 1 has b_j = ⌈4·2^j/d_j⌉ walkers. Group j hunts for time s_j, where s_0 = 30 and s_j = (29/10)·d_j. Later on the groups hunt in the order …, 2, 1, 0. Let γ = 1/7300 and

u_0 = e^{−s_0 D_1} 1,  u_j = e^{−s_j D_{b_j}} u_{j−1}.

So u_j(x) is the probability that a walker started at x survives the killing of groups j, j−1, …, 0 in this order. (In Lean time runs in steps of a small length δ, and e^{−sD} is (1 − δD)^{s/δ}. The s_j are rounded up to multiples of δ.)

**Claim.** 2^j·⟨u_j⟩ ≤ (34/5)·γ·d_j² for every j ≥ 0.

Let E_j = R_2 1{h ≥ 2^j}.

*j = 0.* D_1 v = 1 ≥ v/3, so e^{−tD_1}v ≤ e^{−t/3}v, and u_0 ≤ 3e^{−10} ≤ γ. The claim follows since d_0 ≥ ½.

*Upper bound at each place, j ≥ 1:* u_j ≤ γ(d_j/4 + E_j).

- Before the interval, u_{j−1} ≤ γ((63/20)·d_j + E_j). For j = 1 this holds since u_0 ≤ γ and d_1 ≥ 5/14. For j ≥ 2, u_{j−1} ≤ γ(d_{j−1}/4 + E_{j−1}), and E_{j−1} ≤ E_j + 2d_{j−1} by (5) and (8), and (9/4)·d_{j−1} ≤ (63/20)·d_j.
- If b ≥ 2 and bα ≥ 2^j, then D_b(α + E_j) = bα/h + 1{h ≥ 2^j} + (b − 2)E_j/h ≥ 1: the first term is ≥ 1 where h < 2^j, the second is 1 elsewhere. So under e^{−tD_b} the bound γ(α + E_j) improves to γ(α − t + E_j) as long as b(α − t) ≥ 2^j. Here b_j·d_j/4 ≥ 2^j, and going from (63/20)·d_j down to d_j/4 takes time (29/10)·d_j = s_j.

*Mean, j ≥ 1.* The function decreases during the interval, because D_{b_j}u_{j−1} ≥ 0 and D_{b_j} commutes with its semigroup; and d/dt ⟨u⟩ = −b_j⟨u/h⟩. So ⟨u_j/h⟩ ≤ ⟨u_{j−1}⟩/(s_j b_j) ≤ (5/58)·2^{−j}·⟨u_{j−1}⟩. Where h < 2^j use u_j ≤ 2^j·u_j/h, and elsewhere use the upper bound with (5), (6), (7):

2^j⟨u_j⟩ ≤ 2^j·(5/58)⟨u_{j−1}⟩ + γ(d_j²/2 + 4d_j²) ≤ (5/29)(34/5)·γ·d_{j−1}² + (9/2)·γ·d_j² ≤ ((34/29)(49/25) + 9/2)·γ·d_j² ≤ (34/5)·γ·d_j². ∎

**Survivors and time.** Since b_{j+1} ≤ 8·2^j/d_{j+1} + 1 and d_j ≤ (7/5)·d_{j+1}, we get b_{j+1}⟨u_j⟩ ≤ (34/5)(61/5)·γ·d_j, so

(9) Σ_j b_{j+1}⟨u_j⟩ ≤ 6·(2074/25)/7300 = 12444/182500 < 0.0682,

(10) Σ_j s_j ≤ 30 + (29/10)(6 − ½) = 45.95. [`Survival.lean`]

### 5.5 The hunted walker and the hunters all move

Let finitely many independent walkers x_i, i ∈ I, start from π. For a function F of their places let N F(z) be the square root of the mean of F² given x_k = z. Let P be one step of length δ of all walkers together, P = 1 − δΣ_i L_i, where L_i is L acting on x_i.

**Lemma (moving target).** Let H ⊂ I have b elements, k ∉ H, and let F = 0 whenever x_k = x_i for some i ∈ H. Let G = PF, set to 0 in these places. For small δ, N G ≤ (1 − δD_b) N F.

*Proof.* Fix x_k = z and write F_y for F with x_k = y. All means are over the other walkers. Then

⟨G²⟩ = ⟨G·PF⟩ = B(G, F_z) + δΣ_y q(z,y)⟨G·F_y⟩, where B(f,g) = (1 − δΣ_y q(z,y))⟨fg⟩ − δΣ_{i≠k}⟨f·L_i g⟩.

For small δ, B is symmetric and positive, so B(G,F_z)² ≤ B(G,G)·B(F_z,F_z). Both G and F_z vanish where x_i = z, i ∈ H, so by (3) each of these b walkers gives ⟨f·L_i f⟩ ≥ ⟨f²⟩/h(z) for f = G and f = F_z, and the other walkers give at least 0. So B(G,F_z) ≤ (1 − δΣ_y q(z,y) − δb/h(z))·N G(z)·N F(z). Bound ⟨G·F_y⟩ by N G(z)·N F(y) and divide by N G(z). ∎ [`Good.target`]

Applied step by step, and at each change of group, this gives: a walker of group j + 1, hunted by groups j, j − 1, …, 0 in turn, survives with probability at most ⟨N F⟩ ≤ ⟨u_j⟩. [`Good.EI_surv_le`]

### 5.6 From hunting to merging

Give each walker of the groups 0, …, J + 1 a label and let them start from π independently. Hunt in the order J, J − 1, …, 0. In interval j the walkers of group j hunt all walkers of higher groups, so a group has done its hunting before it is hunted.

**Comparison.** Merging walkers started from the same places have not become one at the end with probability at most the sum, over all labels outside group 0, of the survival probabilities. For the occupied places are always covered by any set of labels that contains all surviving labels: a hunted walker that stands where its hunter stands can be dropped without changing the occupied set, and when a label moves, the occupied set moves to a subset of what the labels then cover. More places only make "more than one left" more likely. In the end only group 0 is left, which is a single walker. [`left_le_surv`]

By (9) this probability is less than 0.0682, averaged over the random start. If J is large the random start covers all of V with probability at least 9/10. So merging walkers started from **every** place, and hence from any A, have not become one by time T with probability at most (10/9)·0.0682 < 0.0758, where T ≤ 45.95 plus a rounding error (at most ¼ in Lean). [`Good.left_le`]

### 5.7 End

Let τ* be the largest τ(A). By the Markov property at time T, τ* ≤ T + 0.0758·τ*, so τ* ≤ 46.2/0.9242 < 50. ∎ [`Good.coal_le`, `coalescence_le`]

In Lean this last step uses only the first-step inequalities for τ. `Definitions.lean` builds the continuous-time processes from their jumps and exponential waiting times, and `Process.lean` and `Theorem.lean` show that the mean times of these processes satisfy the relations. [`mergeTime_le`]
