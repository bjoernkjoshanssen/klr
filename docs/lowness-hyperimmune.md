# Low for KL randomness implies hyperimmune-free

The main theorem is in
[`LownessHyperimmune.lean`](../Klr/LownessHyperimmune.lean):

```lean
Klr.lowForKLR_implies_hyperimmuneFree (A : Klr.Computability.Oracle) :
  Klr.LowForKLR A → Klr.Computability.HyperimmuneFree A
```

The proof constructs a stronger obstruction to lowness:

```lean
Klr.exists_kolmogorovLovelandRandom_not_computablyRandomRelative
  (hA : ¬Klr.Computability.HyperimmuneFree A) :
  ∃ X : Klr.Cantor,
    Klr.KolmogorovLovelandRandom X ∧ ¬Klr.ComputablyRandomRelative A X
```

Thus preservation of even relative computable randomness for every ordinary
KL-random input already forces hyperimmune-freeness. No theorem about lowness
for Martin-Löf randomness, arithmetical complexity of low oracles, or
traceability enters this proof. The further classical implications needed to
conclude that low-for-KLR oracles are computable are outside this change.

## Definitions and their scope

[`RelativizedBetting.lean`](../Klr/RelativizedBetting.lean) directly relativizes
the existing strategy convention. Queries are total functions computable from
the oracle and remain fresh on every transcript. Capital is nonnegative,
starts at one, satisfies binary fairness, and has uniform rational
approximations computable from the oracle. Success means unbounded capital.
Relative computable randomness restricts the scan to the usual input order.

`LowForKLR A` means that every ordinary KL-random sequence is KL-random
relative to `A`. The module proves that a computable oracle recovers the
ordinary definitions, that relative KL randomness implies relative
computable randomness, and that the relative notions and lowness respect
Turing reducibility.

[`Computability/Hyperimmune.lean`](../Klr/Computability/Hyperimmune.lean)
defines hyperimmune-freeness using Mathlib's actual `ComputableIn` relation:
every total function computable from `A` is eventually bounded by an ordinary
total computable function. Its negation provides a total `g` computable from
`A` such that, for every ordinary computable `h` and every cutoff `N`, some
`r ≥ N` satisfies `h r < g r`.

The KL convention is the same total computable-real convention as in the
existing separation theorem. No additional equivalence with general partial
computable-real presentations is asserted here.

## Why the original stage needs a refinement

Fix a finite stage history. The separation proof supplies a short ordinary
program describing the next affine block, but its horizon search uses
bounded advice. A successful advice value exists; arbitrary advice values
need not make that search terminate. Consequently, one cannot simply take
the maximum running time over all candidate programs and declare it a total
computable function.

The attached proof sketch identifies a way around this issue: retain the
finite horizon already returned by the pool search. The new implementation
checks that idea against the existing finite-stage estimates. It does not
modify the original separation construction.

### Retain the pool horizon

[`TimedPool.lean`](../Klr/TimedPool.lean) strengthens the pool interface to
retain both the pool `G` and its finite horizon `V`. The original acceptance
test gives a bound on the high-set inputs that have not read every position
of `G` by `V`. This is stronger than just bounding inputs that miss a pool
position forever.

[`TimedStageHorizon.lean`](../Klr/TimedStageHorizon.lean) proves the relevant
event inclusions. If the block support lies in `G`, then reading the entire
pool leaves no unread rank. The partial-rank event at `V` and the event of a
first rank drop after `V` can therefore be bounded by the finite-horizon
high-set miss event and the low-set eventual-drop event. For a good candidate
this yields bounds below twice the stage error under the old stage law.
After imposing the new syndrome, the first-drop-tail probability is unchanged
for every syndrome. Uniform averaging over syndromes and the computed
minimizer control the combined early-wager and partial-rank objective needed
for the original stage contract; partial-rank probabilities are not assumed
to be individually invariant.

The minimizer retains the repository's truncated support-wager objective,
which counts all wagers at positions in the block support. This dominates
the actual early forced wagers and is bounded by the same full support-wager
cost. It is a slightly stronger finite objective than the one described in
the sketch, and lets the existing exact rational minimization proof apply.

### Termination for every candidate

[`TimedStageReconstruction.lean`](../Klr/TimedStageReconstruction.lean) defines
an ordinary reconstruction program that computes the pool and its retained
horizon, constructs the finite sparse candidate list, and computes the
syndrome at that horizon. Its unused advice coordinate is fixed to zero.

For each fixed history, a single program `e` works for all sufficiently large
trial ranks `r`. At each such rank, it halts for **every** candidate index
`q < r^24`. At least one index returns a block satisfying the probabilistic
stage estimates. These are separate facts: the average-cost argument selects
the good candidate, while the finite syndrome calculation terminates for
all candidates.

The program is fixed before the trial rank. The fixed stage information is
part of its header; only `r` and `q` vary. This quantifier order is recorded in
`TimedStage.exists_eventual_result_family`.

## Computable running times and rank selection

[`TimedProgram.lean`](../Klr/TimedProgram.lean) supplies the ordinary running-time
bound. At a given rank and time, bounded evaluation can decide whether all
`r^24` descriptions have halted. A fixed cutoff handles the finitely many
ranks before eventual termination begins. Ordinary minimization then gives
one total computable function `h(r)` bounding all candidate executions.

This function need not be uniform in the preceding stage history. Once the
history is fixed, its header and cutoff are constants in an ordinary
program. That is exactly what the non-domination assumption needs.

The binary program length grows logarithmically with `r`, uniformly over
`q < r^24`. In addition to the original stage budget

```text
2 * program.length + stage + 1 ≤ rank,
```

the timed construction imposes the stronger eventual bound

```text
4 * program.length ≤ rank.
```

Both hold at every sufficiently large rank. Since `g` escapes the ordinary
computable runtime bound, some rank meets all the eventual requirements and
has `h(r) ≤ g(r)`. Every candidate description then halts within `g(r)`,
including the candidate satisfying the stage estimates.

[`TimedStageConstruction.lean`](../Klr/TimedStageConstruction.lean) proves
this extension theorem beyond any requested support cutoff.
[`TimedStageRecursion.lean`](../Klr/TimedStageRecursion.lean) retains the timed
description as part of the extension selected by classical choice. The
resulting infinite sequence has disjoint supports, the original stage
estimates for every eventually protected strategy, and a timed description
at every stage. Keeping the extra invariant inside the choice is essential:
choosing only from the weaker original step relation would lose it.

## A direct rational martingale

The implementation uses a direct martingale, so no Schnorr-test formalization
is needed. For a valid affine code `c` and prefix `v`, its account is

```text
2^(length v) * fairCoin(event c ∩ cylinder v).
```

This is an exactly computable nonnegative rational martingale. Its initial
value is `2^(-rank c)`. On an input satisfying the affine equations, its value
becomes one as soon as the prefix covers all coordinates of the code.

Only descriptions recognized by bounded execution contribute. Account group
`k` sums programs of length at most `k` at ranks `4k`, `4k+1`, `4k+2`, and
`4k+3`, with each rank evaluated for `g(rank)` steps; the group is scaled by
`1/32`. There are at most `2^(k+1)` such programs. The group's initial capital
is consequently at most `2^(-3k-2)`, hence at most `2^(-2k-2)`.

This is precisely the hypothesis of the existing `Splitting.SmallMartingales`
reserve construction. It combines the groups, weighted by `2^k`, into one
total positive rational martingale using finite sums at each input prefix.
Every finite capital calculation makes only finitely many queries to `g`.
The proof therefore establishes actual `ComputableIn` computability of the
capital, not just the existence of a convergent mathematical series.

The quarter-rank description bound puts each selected program in its rank
group. On a solution of its block, the combined reserve eventually has
capital at least `2^k / 32`. The original stage budget forces these groups
to grow without bound. Hence the martingale succeeds on every input meeting
all the constructed block equations.

The finite accounts, grouping, relative computability, and success proofs
are in `TimedAffineCapital.lean`, `TimedAffineAccounts.lean`, and
[`TimedAffineMartingale.lean`](../Klr/TimedAffineMartingale.lean).

## Final assembly

The existing infinite block law almost surely satisfies every block equation.
The preserved stage estimates also imply that almost every input under that
law is ordinary KL-random. Choose an input in the intersection of those two
full-measure sets. It is KL-random, while the martingale computed from `g`
succeeds on it. If `g` is computable from `A`, that input is not computably
random relative to `A`, and therefore is not KL-random relative to `A`.

This contradicts `LowForKLR A` whenever `A` is not hyperimmune-free. All stage
existence, termination, computability, capital, and probability obligations
are discharged in the Lean theorem. Mathlib remains the only external
dependency.

## Verification

The full library passes `lake --wfail build`. The main implication and the
stronger witness theorem have exactly the standard axiom dependencies
`propext`, `Classical.choice`, and `Quot.sound`. The same audit applies to the
runtime-bound, timed-stage, relative-capital-computability, and
computable-oracle-equivalence endpoints. There are no admitted proofs or new
axioms in this development.

The principal checks can be repeated after importing `Klr`:

```lean
#print axioms Klr.lowForKLR_implies_hyperimmuneFree
#print axioms Klr.exists_kolmogorovLovelandRandom_not_computablyRandomRelative
```
