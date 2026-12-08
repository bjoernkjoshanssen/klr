# KL and ML randomness coincide below the first jump

This development concerns only Section 2 of the manuscript communicated by
Keshav Srinivasan, dated 7 December 2026. It proves the fully relativized
statement

$$
R\le_T A' \quad\Longrightarrow\quad
\bigl(R\in\mathrm{KLR}^A \;\Longleftrightarrow\;
R\in\mathrm{MLR}^A\bigr).
$$

For the computable empty oracle this excludes every sequence in `KLR \ MLR`
from the degrees below `0'`. Together with the existing fifth-jump upper
bound, it gives a separating sequence below `0^(5)` that is not below `0'`.

**Status: the fully relativized collapse is proved**, including the relative
randomness foundations, universal test with finite stages, prefix invariance,
adaptive splitting, relative highness, relative DNC, parameterized oracle
fixed points, relative c.e. completeness, and the final degree contradiction.
The statement uses the repository's existing total fresh-scan KL convention
with uniformly computable real capital. Mathlib is the only external library
dependency.

The main entry points are

```lean
Klr.kolmogorovLovelandRandomRelative_iff_martinLofRandomRelative_below_jump
Klr.kolmogorovLovelandRandom_iff_martinLofRandom_below_firstJump
Klr.exists_separating_sequence_below_fifth_not_below_firstJump
```

## Assessment of the manuscript

The mathematical review found no substantive gap in Section 2 under the
repository's total fresh-scan convention. Relative computable randomness and
relative KL randomness already use that convention in
[`RelativizedBetting.lean`](../Klr/RelativizedBetting.lean). The new construction
can produce a total strategy directly; it does not require an additional
equivalence with a general partial-real presentation of KL randomness.

The main new construction is an adaptive source/filler split. After reading
a source bit, the router may omit the next physical position as a filler.
The decision uses the source transcript and the base oracle, never a filler
value. A universal relative ML test selects the omissions.

The source must be non-ML-random: otherwise it misses a test level, so the
router eventually stops omitting positions. Source and input then have the
same tail after finite prefixes, contradicting nonrandomness of the input.
Conversely, source nonrandomness makes every pending test level eventually
trigger an omission, so there are infinitely many fillers.

Source computable randomness follows by copying a monotone source martingale
along the physical source scan. Filler computable randomness relative to
the source requires a more involved total simulation. While a virtual
computation waits, the physical strategy reads fresh source coordinates
with zero wagers. This never consumes a future filler betting coordinate.
Clipping rational wager fractions to `[-1,1]` enforces fairness and
nonnegative capital even for source oracles on which the simulated program
is incorrect or divergent. Genuine legal wagers are unchanged by clipping.

Formalizing that simulation needs both safety and progress proofs. On every
input, physical queries must remain fresh and wagers legal. On the actual
input, every virtual computation and every requested filler must eventually
be reached. The scheduler must retain simulation progress or use increasing
bounded searches; a fixed amount of work restarted from scratch would not
prove the required progress.

## Checked interfaces

### Relative effective opens and ML tests

[`RelativizedEffectiveOpen.lean`](../Klr/RelativizedEffectiveOpen.lean) defines
`REPredRelative A W` using a bounded Boolean recognizer whose computation is
proved with Mathlib's actual `ComputableIn`. The input belongs to `W` exactly
when some stage accepts. The API includes composition, conjunction,
existential projection, oracle strengthening, and the bridge from domains
of genuine `RecursiveIn` partial functions.

Every recognizer is represented by a natural-number program in the existing
finite-oracle simulation. The converse is also proved. Thus a code represents
the entire uniformly enumerable family of cylinders, not a handpicked
subclass of effective opens.

[`RelativizedMartinLof.lean`](../Klr/RelativizedMartinLof.lean) supplies
`MartinLofTestRelative A` and `MartinLofRandomRelative A X`. Tests carry one
program for all levels and the usual geometric measure bound. The set-based
formulation is equivalent. Relative randomness is monotone with respect to
oracle strength, is conull for each fixed oracle, and agrees with the
existing ordinary definition whenever the oracle is computable.

The measure and effectiveness arguments in
[`RelativizedMLImpliesKL.lean`](../Klr/RelativizedMLImpliesKL.lean) prove

```lean
Klr.MartinLofRandomRelative.kolmogorovLovelandRandomRelative
Klr.MartinLofRandomRelative.computablyRandomRelative
```

These statements use the actual relative tests and the existing relative
strategies, including uniformly computable real capital. The proof builds
one relative ML test covering the success set of each strategy. Fresh
transcripts have their usual fair-coin measure, and the maximal inequality
supplies the test bounds.

### Finite-prefix and tail invariance

[`RelativizedPrefixInvariance.lean`](../Klr/RelativizedPrefixInvariance.lean)
proves that relative ML randomness is invariant under prepending or dropping
any finite word. Dropping a bit preserves fair-coin measure. Taking the
preimage under prepending a fixed bit increases measure by at most a factor
of two; shifting a test by one level absorbs that factor. Both operations
preserve uniform relative effectiveness.

The resulting API includes

```lean
Klr.martinLofRandomRelative_cons_iff
Klr.martinLofRandomRelative_prepend_iff
Klr.martinLofRandomRelative_drop_iff
Klr.martinLofRandomRelative_iff_of_tail_eq
```

The last theorem allows different finite offsets: if there are `m` and `n`
with `X (m + k) = Y (n + k)` for every `k`, then `X` and `Y` have the same
relative ML-randomness status. This is the form used by the router.

### A universal relative test with finite stages

[`FiniteClopen.lean`](../Klr/FiniteClopen.lean) computes the measure of a
finite union of cylinders as a rational number. At the maximum listed word
length, it counts the words covered by at least one listed cylinder and
divides by the corresponding power of two. The proof identifies this
rational value with the actual fair-coin measure. Overlaps and repetitions
are handled by the union, so the result is not restricted to prefix-free
lists.

[`TrimmedOpenStages.lean`](../Klr/TrimmedOpenStages.lean) uses this exact
rational measure to trim an arbitrary cylinder enumeration to a budget
`2^-n`. A proposed cylinder is admitted exactly when its union with the
previous finite stage still satisfies the budget. The stages increase,
their infinite union satisfies the bound, and a level that already meets
the bound is preserved in full.

[`RelativeOpenStages.lean`](../Klr/RelativeOpenStages.lean) dovetails words
and bounded oracle simulations to enumerate the cylinders of every
program-coded relative open family. It also proves the converse bridge:
uniformly oracle-computable finite cylinder lists give a uniformly
relatively effectively open family.

[`UniversalMartinLof.lean`](../Klr/UniversalMartinLof.lean) combines these
ingredients. Write `V[e,n]` for program `e`'s level `n` after clipping it to
budget `2^-n`. The universal levels are

$$
U_n^A=\bigcup_e V[e,n+e+1],\qquad
\sum_e 2^{-(n+e+1)}=2^{-n}.
$$

Stage `s` combines the first `s` clipped stages of the first `s` programs.
The implementation proves both the measure bound and universality against
the existing definition of relative ML randomness. The resulting object is

```lean
Klr.universalMartinLofTestRelative (A : Oracle) :
  Klr.UniversalMartinLofTestRelative A
```

The [staged-test interface](../Klr/StagedMartinLof.lean) records the test,
its uniformly oracle-computable finite lists, monotonicity in the stage
parameter, equality of each level with its stage union, and the equivalence
between nonrandomness and failure of this test. The finite stage function
is the explicit clipping and mixing algorithm. Classical choice selects
only a program code representing the already proved effective family.

**Nesting between different test levels is unnecessary.** The router uses
persistence of a witness within its fixed level, which follows from stage
monotonicity. A counter that advances by only one cannot cross a level
missed by the source, whether or not successive levels are nested.

### Source routing and nonrandomness

[`AdaptiveSource.lean`](../Klr/AdaptiveSource.lean) first gives a general
answer-sequence API for total relative scans. The answer sequence is
computable from the base oracle joined with the input, and it is computably
random relative to the base oracle whenever the input is KL-random there.

It then implements the source half of the manuscript's router for an
arbitrary oracle-computable Boolean rule on finite source transcripts.
Each `true` decision reserves one unread physical bit. The next source
coordinate after `n` answers lies between `n` and `2*n`, and extending the
source transcript always strictly advances the coordinate. These bounds
prove totality and freshness on every possible transcript.

The generic source results are:

```lean
Klr.AdaptiveSource.source_reduces
Klr.AdaptiveSource.source_computablyRandom
```

[`AdaptiveRouter.lean`](../Klr/AdaptiveRouter.lean) implements the test-level
counter. After reading a source prefix of length `n + 1`, it checks that
prefix against finite stage `n + 1` of its current level. A successful check
advances the counter by one and reserves the next physical coordinate as a
filler. If `j(n)` is the counter before source bit `n`, the exact coordinate
identity is

$$
S(n)=R(n+j(n)).
$$

[`AdaptiveTestRouter.lean`](../Klr/AdaptiveTestRouter.lean) connects this
counter to any staged universal test. If the source were ML-random, it
would miss one level. Soundness of every finite check bounds the counter
by that level. A bounded monotone natural counter eventually stabilizes;
the coordinate identity then gives equality of source and input tails.
Finite-prefix invariance contradicts the input's nonrandomness. Thus the
source is non-ML-random.

Universality now places the source in every level. Every membership witness
persists at later stages, and the growing source prefix eventually contains
that witness. Consequently the counter is unbounded, and infinitely many
physical filler coordinates are designated. The proof also establishes
that none is ever read by the source scan, including at later times.

### Canonical filler extraction and degree bounds

[`FillerExtraction.lean`](../Klr/FillerExtraction.lean) defines the `k`th
filler using the unique source time `n` at which the counter advances from
`k` to `k + 1`. Its physical position is

$$
p_k=n+k+1,\qquad Z(k)=R(p_k).
$$

The positions are strictly increasing and enumerate exactly the designated
filler set. Their computation uses only `A` and `S`: search through source
prefixes until level `k` advances. The proved unboundedness guarantees that
this search terminates. This is a proof using actual relative computability,
not an assumed search oracle. The filler values additionally use `R`.

[`AdaptiveSplitting.lean`](../Klr/AdaptiveSplitting.lean) instantiates the
entire construction with `universalMartinLofTestRelative A`, removing the
abstract staged-test parameter. For an input
`R ∈ KLR^A \ MLR^A`, its concrete source `S` and filler `Z` satisfy:

- `S ∈ CR^A \ MLR^A`;
- the filler positions form a strictly increasing enumeration of an infinite
  set and are disjoint from all source positions;
- the position function is computable in `A ⊕ S`;
- `(A ⊕ S) ⊕ Z ≤ A ⊕ R`;
- if `R ≤ A'`, then `(A ⊕ S) ⊕ Z ≤ A'`.

The principal concrete statements are

```lean
Klr.AdaptiveSplitting.source_filler_spec
Klr.AdaptiveSplitting.fillerPosition_computableIn_source
Klr.AdaptiveSplitting.source_filler_join_reduces_firstJump
```

The source-only computation of filler positions lets the betting simulator
find future filler coordinates without consulting their values. Relative
computable randomness of the filler is established by the following
simulation, which completes the splitting properties needed by the target.

### Rational capital and finite-source computation

[`RelativizedRationalCapital.lean`](../Klr/RelativizedRationalCapital.lean)
proves that a successful relative computable real martingale has a successful
rational martingale in the same oracle. The rational capital starts at one,
is at least `1/4` on every word, and dominates half the original real
capital. Its exact signed wager fraction is

$$
w(v)=\frac{q(v1)-q(v0)}{2q(v)},\qquad |w(v)|<1,
$$

and the multiplicative update recovers each child capital exactly. This
gives the reusable equivalence

```lean
Klr.computablyRandomRelative_iff_no_reserved_rational
```

[`Computability/FiniteSource.lean`](../Klr/Computability/FiniteSource.lean)
compiles a function computable in `A ⊕ S` to a fixed ordinary partial
program operating on finite joined-oracle tables. Building such a table
uses only the available oracle `A` and the supplied finite source prefix.
Value soundness follows from the actual oracle-program approximation
theorem, independently of the halting-domain enumeration.

The bounded approximator searches all available shorter source prefixes.
This matters: evaluating only the entire growing table would not supply
a fixed runtime bound for the successive computations. Retaining shorter
tables keeps one successful finite computation available forever. For
each fixed input word `v`, there are source-length and time thresholds
beyond which every true source prefix returns the correct value.

[`SourceApproximation.lean`](../Klr/Computability/SourceApproximation.lean)
packages soundness, actual `A`-computability, and this strong completeness
property. The constructor

```lean
Klr.Computability.SourceApproximation.of_computableIn
```

derives the package from actual computation in `A ⊕ S`. In particular,
using the source-cache length itself as the time budget eventually succeeds
for each fixed virtual wager. No convergence modulus or stronger oracle is
needed by the scheduler.

### A total strategy and the randomness of the filler

[`AdaptiveFillerCoordinates.lean`](../Klr/AdaptiveFillerCoordinates.lean)
computes the finite list of fillers designated by a finite source cache.
Extending that cache preserves all existing indices. The list is strictly
increasing, its length is the test counter, and its entries are disjoint
from every source query. On the actual source, each listed coordinate
agrees with the corresponding canonical filler position.

The state in [`FillerScheduler.lean`](../Klr/FillerScheduler.lean) consists
of two finite words: the source answers already read and the filler answers
already wagered on. It performs one physical query at each step:

- If the next filler coordinate and its rational wager are both available,
  query that coordinate and extend the filler cache.
- Otherwise query the next source coordinate with zero wager and extend
  the source cache.

The code proves freshness on every raw transcript, even when the approximation
never converges or produces incorrect wagers on a different source. The
[computability module](../Klr/FillerSchedulerComputable.lean) proves every
query is total and computable in `A`. The
[capital module](../Klr/FillerSchedulerCapital.lean) clips each proposed
fraction to `[-1,1]` and constructs an exactly fair, nonnegative rational
capital process, also computable in `A`.

[`FillerSimulation.lean`](../Klr/FillerSimulation.lean) proves that, on the
intended input, the caches are exactly prefixes of `S` and `Z`.
[`FillerSimulationProgress.lean`](../Klr/FillerSimulationProgress.lean)
then proves that every finite filler prefix is eventually reached. If the
filler count were bounded, it would stabilize; every subsequent query would
enlarge the source cache. Eventually the next filler position and its
wager would both be available, contradicting stabilization. Unit increments
ensure that every exact filler count is attained.

Finally, [`FillerRandomness.lean`](../Klr/FillerRandomness.lean) proves the
capital identity

$$
\text{physical capital at time }t
   =q(\text{filler cache at time }t).
$$

Waiting leaves capital unchanged. At an actual filler step, finite-source
soundness supplies the true wager, clipping does nothing, and the rational
martingale update gives the identity at the next step. Since every filler
prefix is reached, an unbounded virtual martingale makes the physical KL
strategy succeed on `R`, contradicting relative KL randomness.

The concrete theorem is

```lean
Klr.AdaptiveSplitting.filler_computablyRandom
```

and the completed splitting API is

```lean
Klr.AdaptiveSplitting.source_filler_randomness
Klr.AdaptiveSplitting.exists_source_filler
Klr.AdaptiveSplitting.exists_source_filler_below_firstJump
```

In mathematical terms, a hypothetical `R ∈ KLR^A \ MLR^A` below `A'`
now gives actual `S` and `Z` with

$$
S\in\mathrm{CR}^A\setminus\mathrm{MLR}^A,\qquad
Z\in\mathrm{CR}^{A\oplus S},\qquad
(A\oplus S)\oplus Z\le_T A'.
$$

### Relative highness from computable randomness

[`RelativeHighness.lean`](../Klr/RelativeHighness.lean) proves

$$
Y\in\mathrm{CR}^{A}\setminus\mathrm{MLR}^{A}
\quad\Longrightarrow\quad
A''\le_T(A\oplus Y)'.
$$

This is the relative highness direction associated with Nies, Stephan, and
Terwijn, [*Randomness, relativization and Turing degrees*, Proposition 4.1
and Theorem 4.2](https://www.math.ru.nl/~terwijn/publications/jslrevision.pdf).
The proof here uses a direct martingale argument, so no Schnorr-randomness
definition or intermediate equivalence is needed.

First, [`StagedTestHitting.lean`](../Klr/StagedTestHitting.lean) computes
covering stages for a failed universal test. Membership in a finite stage is
decided by reading a prefix long enough to resolve every listed cylinder.
Searching for an accepting stage uses only `A ⊕ Y`; universality proves
termination. Selecting any successful stage suffices. For the even levels,
write this function as `f`, so

$$
Y\in U^A_{2(k+1),f(k)}.
$$

If an `A`-computable function `g` satisfies `f(k) ≤ g(k)` arbitrarily far
out, stage monotonicity places `Y` in arbitrarily high members of the
uniformly `A`-computable clopen family

$$
V_k=U^A_{2(k+1),g(k)},\qquad \lambda(V_k)\le 2^{-2(k+1)}.
$$

[`ClopenCapital.lean`](../Klr/ClopenCapital.lean) computes the conditional
capital of any finite cylinder union exactly as a rational number. Actual
intersection and union measures handle overlapping cylinders and repetitions.
[`ClopenSeries.lean`](../Klr/ClopenSeries.lean) then constructs

$$
D(\sigma)=\sum_{k\ge0}2^{k+1}
\frac{\lambda(V_k\cap[\sigma])}{\lambda([\sigma])}.
$$

The sum is fair and nonnegative, with `D(empty) ≤ 1`. Its tail from index
`N` is bounded by `2^|sigma| * 2^-N`. This explicit bound makes the real
capital uniformly `A`-computable. Adding the constant `1 - D(empty)` gives
initial capital exactly one and preserves fairness and nonnegativity. The
rational approximation truncates both `D(sigma)` and `D(empty)` at
`N = |sigma| + n + 1`, giving error at most `2^-n`.

Every membership in `V_k` eventually makes its conditional-capital term
equal one, paying `2^(k+1)`. Arbitrarily high hits therefore force success,
contradicting `Y ∈ CR^A`. Consequently `f` eventually strictly exceeds each
total `A`-computable function. The concrete theorem in
[`RandomnessDomination.lean`](../Klr/RandomnessDomination.lean) is

```lean
Klr.ComputablyRandomRelative.exists_dominating
```

The degree-theoretic step is also proved for the actual oracle machines.
[`Computability/JumpLimit.lean`](../Klr/Computability/JumpLimit.lean) shows
that `E'` computes the limit of any uniformly `E`-computable Boolean table
whose rows eventually stabilize. The jump decides whether a candidate stage
has a later disagreement; relative minimization finds a stable stage. A
computable convergence modulus is not assumed.

[`Computability/Highness.lean`](../Klr/Computability/Highness.lean) uses a
function `f ≤_T E` dominating every total `A`-computable function, with the
explicit hypothesis `A ≤_T E`, to make bounded checks of relative Pi-2
predicates eventually correct. When every input has a witness, a total `A`-computable
function bounds the witnesses needed for each finite initial segment, and
domination makes all those checks succeed eventually. If an input has no
witness, every sufficiently long check fails. The jump-limit theorem thus
decides the predicate in `E'`.

To apply this to `A''`,
[`Computability/DoubleJumpHierarchy.lean`](../Klr/Computability/DoubleJumpHierarchy.lean)
constructs an actual Sigma-2 presentation of halting relative to `A'`.
The bounded `A`-computable approximations to the bits of `A'` stabilize on
every fixed finite oracle table. A fixed bounded trial with oracle `A'`
succeeds exactly when the corresponding approximated trial eventually
always succeeds. Existential quantification over the trial and stabilization
stage gives the required Sigma-2 formula. This closes the second-jump
reduction without assuming a completeness theorem for the hierarchy.

The resulting reusable interfaces are

```lean
Klr.Computability.OracleJump.doubleJump_reduces_jump_of_dominating
Klr.ComputablyRandomRelative.high_of_not_martinLofRandom
Klr.ComputablyRandomRelative.martinLofRandom_of_not_high
```

### Joins and the final degree contradiction

[`Computability/Join.lean`](../Klr/Computability/Join.lean) defines ordinary
even/odd joins of Boolean oracles and proves their least-upper-bound
property for the actual `Reduces` relation. It also connects reductions of
Boolean sets to typed `ComputableIn` and supplies the computation lemmas
used by the source scan.

[`Computability/JumpObstruction.lean`](../Klr/Computability/JumpObstruction.lean)
proves the degree calculations needed at the end of the manuscript. Suppose

$$
A''\le_T E',\qquad E\oplus Z\le_T A'.
$$

Then the following second-highness inequality is impossible:

$$
E''\le_T(E\oplus Z)'.
$$

Indeed, it would give

$$
E''\le_T(E\oplus Z)'\le_T A''\le_T E',
$$

contrary to jump strictness. Separately, `E' ≤ A'` is impossible because it
would imply `A'' ≤ A'`. This shorter chain avoids the manuscript's optional
passage through a third jump.

These are direct theorems about reductions. Highness supplies the first
hypothesis for the concrete source; relative completeness supplies the
reduction used in the last contradiction.

### The filler is ML-random relative to the source join

[`FirstJumpConsequences.lean`](../Klr/FirstJumpConsequences.lean) applies
relative highness to the actual splitting construction. Set `E = A ⊕ S`.
The source is in `CR^A \ MLR^A`, so `A'' ≤ E'`. The already proved bound
`E ⊕ Z ≤ A'` also gives `E' ≤ A''`. Thus

$$
E'\equiv_T A''.
$$

If the filler were not ML-random relative to `E`, its proved computable
randomness would give `E'' ≤ (E ⊕ Z)'` by another application of highness.
The jump obstruction above rules this out. Hence

$$
Z\in\mathrm{MLR}^{E},\qquad E\oplus Z\le_T A'.
$$

The concrete theorems are

```lean
Klr.AdaptiveSplitting.source_join_high
Klr.AdaptiveSplitting.source_jump_equivalent_doubleJump
Klr.AdaptiveSplitting.filler_martinLofRandom
Klr.AdaptiveSplitting.exists_high_source_martinLof_filler_below_firstJump
```

### Single-valued oracle programs and self-reference

The old `OracleJump.partial_table` supplies halting domains. Arbitrary raw
finite-prefix simulation programs may nevertheless return different values
on different prefix lengths. The DNC argument needs a single-valued partial
function at each numerical index.

[`Computability/OracleEnumeration.lean`](../Klr/Computability/OracleEnumeration.lean)
defines `OracleEnumeration.eval A e n : Part Nat` by actual relative search
for the first successful bounded trial. This gives a single selected output.
The interpreter is uniformly recursive in `A` in both program and input.
Every actual `A`-recursive partial function has a code: the existing
`OracleCode` interpreter supplies a sound finite-table ordinary program,
all of whose successful trials return the intended value. Canonical selection
therefore preserves that value, and completeness gives every defined output.

Parameterization requires care. Directly precomposing an arbitrary raw trial
program could alter its running times and hence which conflicting output is
selected first. Instead,
[`OracleEnumerationParameter.lean`](../Klr/Computability/OracleEnumerationParameter.lean)
compiles a sound finite-table implementation of the entire universal evaluator
and parameterizes that implementation. For each fixed oracle `A`, it proves
the existence of an ordinary computable function `s` with

$$
\operatorname{eval}^A(s(e,a),n)
 =\operatorname{eval}^A(e,\langle a,n\rangle).
$$

The finite program defining `s` may depend nonuniformly on the fixed oracle.
No uniform choice of this parameterizer across all oracles is asserted or
needed. [`OracleFixedPoint.lean`](../Klr/Computability/OracleFixedPoint.lean)
then proves the parameterized relative recursion theorem: for every actual
uniformly `A`-recursive body `psi`, there is an ordinary computable family
of indices `b` such that

$$
\operatorname{eval}^A(b(e),n)=\psi(e,b(e),n).
$$

The diagonal specialization supplies the self-referential indices used below.
The definition in [`DNC.lean`](../Klr/Computability/DNC.lean) is precisely
`∀ e, f e ∉ OracleEnumeration.eval A e e`. Value completeness also proves
that a DNC function cannot be computable in its base oracle.

### Relative ML randomness computes DNC

[`RelativeDNC.lean`](../Klr/RelativeDNC.lean) proves a slightly more general
avoidance theorem. For any partial numerical function `d` recursive in `E`,
an `E`-ML-random sequence `Z` computes a total function avoiding `d(e)` at
every input `e`.

At level `n` of the test, index `e` forbids the cylinder of a word `sigma`
exactly when

$$
|\sigma|=n+e+1,\qquad \operatorname{encode}(\sigma)\in d(e).
$$

Single-valuedness and injectivity of the word encoding give at most one
forbidden cylinder for each `e`. Its measure is at most `2^(-(n+e+1))`, so
the union over `e` has measure at most `2^-n`. The relative partial graph is
enumerable by actual computation, making the test uniformly `E`-effective.

Choose a level `n` avoided by `Z`. Then

$$
f(e)=\operatorname{encode}(Z\mathbin{\upharpoonright}(n+e+1))
$$

avoids `d(e)` for every `e`. This function is computable from `Z` alone; the
chosen finite offset `n` is a constant in its program. No effective selection
of that offset is claimed. Taking `d(e) = eval E e e` proves

```lean
Klr.MartinLofRandomRelative.exists_dnc
```

This shifted-prefix test replaces the manuscript's finite-correction step
and obtains the same oracle bound without a separate patch of the function.

### Convergence bounds for computations in a c.e. oracle

[`CEStages.lean`](../Klr/Computability/CEStages.lean) turns a bounded recognizer
of `C` relative to `E` into monotone stage oracles: the answer at coordinate
`i` is true if some earlier recognizer stage has accepted `i`. These stage
oracles need not have finite support. Only their finite prefixes are used.
Each coordinate converges to `C`, and agreement on a fixed finite prefix
is permanent.

[`CEApproximation.lean`](../Klr/Computability/CEApproximation.lean) proves:
if `E ≤ C`, `C` is c.e. in `E`, and a total function `h` is computable in `C`,
then there are an `E`-computable optional approximation `a(n,s)` and a
`C`-computable function `m` with

$$
s\ge m(n)\quad\Longrightarrow\quad a(n,s)=\operatorname{some}(h(n)).
$$

At stage `s`, the approximation retains all prefix lengths `0,...,s`, runs
their ordinary compiled simulations with bound `s`, and selects the first
successful prefix. Retaining the shorter tables is essential: evaluating
only the entire growing table need not give one persistent time bound.

Using `C`, together with `E ≤ C`, a finite readiness check looks for a prefix
`j ≤ s` that already agrees with the true oracle and whose true bounded
computation succeeds. Such a certificate eventually exists. Its agreement
persists, all earlier prefixes are also correct, and the successful trial
at `j` remains successful at later time bounds. The first successful prefix
therefore always returns `h(n)` from then onward. Longer inaccurate prefixes
cannot displace it. Actual relative search for a readiness certificate gives
the function `m`, computable in `C` itself.

### Relative c.e. completeness

[`Arslanov.lean`](../Klr/Computability/Arslanov.lean) proves the DNC form of
the relative completeness criterion:

$$
E\le_T C,\quad C\text{ c.e. in }E,\quad
h\le_T C,\quad h\text{ DNC relative to }E
\quad\Longrightarrow\quad E'\le_T C.
$$

The actual fixed-point theorem produces a computable index family `b(e)`.
Its diagonal computation waits for a stage `s` at which the bounded jump
enumeration has witnessed `e ∈ E'` and the approximation `a(b(e),s)` is
defined, then outputs that value.

If a true jump member has not appeared by `m(b(e))`, every successful waiting
stage is beyond the convergence bound. The diagonal output is then
`h(b(e))`, contradicting DNC. Hence membership in `E'` is decided by its
finite approximation at stage `m(b(e))`. This Boolean test is computable in
`C`, using the proved `E ≤ C`, the `C`-computable modulus, and the ordinary
computable fixed-point family. No separate least-entry-stage construction is
needed.

The exported theorem is

```lean
Klr.Computability.Arslanov.relative_complete
```

### The final collapse and the two jump bounds

[`BelowFirstJump.lean`](../Klr/BelowFirstJump.lean) sets `E = A ⊕ S` and
`C = A'` for the hypothetical counterexample. The proved joint bound gives
`E ≤ C` and `Z ≤ C`. The actual halting jump is c.e. in `A`, hence in `E`.
The relative ML-randomness of `Z` supplies an `E`-DNC function computable
from `Z`, and therefore from `C`. Relative completeness now gives

$$
E'\le_T A',\qquad A''\le_T E',
$$

contradicting jump strictness. This proves relative KL-to-ML below `A'`.
The existing ML-to-KL implication gives the equivalence. The zero-oracle
specialization uses the proved recovery of the ordinary randomness definitions.

[`SeparationJumpBounds.lean`](../Klr/SeparationJumpBounds.lean) combines the
collapse with the previously constructed fifth-jump separator:

$$
\exists R\in\mathrm{KLR}\setminus\mathrm{MLR},\qquad
R\le_T0^{(5)}\quad\text{and}\quad R\nle_T0'.
$$

The last conclusion is nonreducibility to `0'`; it makes no claim that the
sequence computes `0'`. There are no remaining proof obligations for this
collapse under the stated KL convention. Reverse reconstruction from the
source and filler is unnecessary for the argument, and the other results
in the manuscript remain outside this development.

## Verification

The full library passes `lake --wfail build` with the existing Lean 4.36.0
and Mathlib 4.36.0 pins. The transitive axiom audit uses only `propext`,
`Classical.choice`, and `Quot.sound`. No additional axioms or proof holes
are introduced. The new definitions and all proved modules are imported
by the main `Klr` entry point and included in the existing CI audit.

Representative checks after `import Klr` are:

```lean
#print axioms Klr.MartinLofRandomRelative.kolmogorovLovelandRandomRelative
#print axioms Klr.martinLofRandomRelative_iff_of_computable
#print axioms Klr.martinLofRandomRelative_iff_of_tail_eq
#print axioms Klr.universalMartinLofTestRelative
#print axioms Klr.AdaptiveSplitting.source_filler_spec
#print axioms Klr.AdaptiveSplitting.fillerPosition_computableIn_source
#print axioms Klr.AdaptiveSplitting.source_filler_join_reduces_firstJump
#print axioms Klr.computablyRandomRelative_iff_no_reserved_rational
#print axioms Klr.AdaptiveSplitting.filler_computablyRandom
#print axioms Klr.AdaptiveSplitting.exists_source_filler_below_firstJump
#print axioms Klr.ComputablyRandomRelative.exists_dominating
#print axioms Klr.Computability.OracleJump.doubleJump_reduces_jump_of_dominating
#print axioms Klr.ComputablyRandomRelative.high_of_not_martinLofRandom
#print axioms Klr.AdaptiveSplitting.filler_martinLofRandom
#print axioms Klr.AdaptiveSplitting.exists_high_source_martinLof_filler_below_firstJump
#print axioms Klr.Computability.OracleJump.high_join_below_jump_obstruction
#print axioms Klr.Computability.OracleEnumeration.exists_parameterized_fixed_point
#print axioms Klr.MartinLofRandomRelative.exists_dnc
#print axioms Klr.Computability.CEApproximation.exists_approximation
#print axioms Klr.Computability.Arslanov.relative_complete
#print axioms Klr.kolmogorovLovelandRandomRelative_iff_martinLofRandomRelative_below_jump
#print axioms Klr.kolmogorovLovelandRandom_iff_martinLofRandom_below_firstJump
#print axioms Klr.exists_separating_sequence_below_fifth_not_below_firstJump
```
