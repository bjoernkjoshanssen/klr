# KL and Martin-Löf randomness

A Lean formalization project investigating Chenghua Liu and Boning Meng,
[*Separating Kolmogorov–Loveland randomness from Martin-Löf randomness*](https://arxiv.org/abs/2611.31004),
version 1, 23 November 2026.

**Status: the separation theorem is proved for the repository's total
computable-real strategy convention.** The actual simultaneous stage
construction, bounded-advice horizon search, computed syndrome, short
reconstruction programs, and infinite-sequence assembly discharge every
construction hypothesis. The project also proves `MLR → KLR`, hence proper
inclusion of the two defined classes. No part of the construction or the
paper's conclusion is assumed as an axiom.

[Separation.lean](Klr/Separation.lean) proves the assumption-free theorem
`Klr.exists_kolmogorovLovelandRandom_not_martinLofRandom`:

```lean
∃ X : Klr.Cantor,
  Klr.KolmogorovLovelandRandom X ∧ ¬ Klr.MartinLofRandom X
```

`KolmogorovLovelandRandom` uses total strategies with uniformly computable real
capital. The partial-program development implements Merkle's even/odd
totalization for rational wagers, including cached-answer replay and an exact
capital simulation. Its precise scope is recorded in the
[Miller–Nies note](docs/miller-nies.md). Total computable-real strategies now
have a proved success-preserving rational normalization. A general partial
computable-real source interface and its conversion remain separate obligations.
Thus the completed theorem should be read with this explicit convention; it
does not silently claim an additional equivalence with every partial-real
presentation of KL randomness.

## Base-four non-invariance

The repository also proves that **base-four KL randomness does not imply
binary KL randomness** under the canonical grouping of adjacent bits, using
the same total computable-real convention in both bases:

```lean
∃ X : Klr.Cantor,
  Klr.BaseFour.KolmogorovLovelandRandom (Klr.BaseFour.pairDigits X) ∧
  ¬Klr.KolmogorovLovelandRandom X
```

The entry point is
[`Klr.exists_baseFour_random_not_binary_random`](Klr/BaseInvariance.lean).
The converse implication is proved, giving the proper-inclusion theorem
`Klr.binary_random_ssubset_baseFour_random`. Four-symbol strategies are
defined explicitly, with freshness, uniform computability of real capital,
and four-way fairness. The theorem is stated on digit streams and their
canonical grouping.

The construction defeats every pair-respecting binary strategy while making
both coordinate halves non-ML-random. The separately proved theorem
[`Klr.kolmogorovLovelandRandom_even_or_odd`](Klr/Splitting.lean)
then rules out binary KL randomness. This even/odd instance of the
Merkle–Miller–Nies–Reimann–Stephan splitting theorem uses a concrete rational
source program and the existing totalization theorem.

The [base-four note](docs/base-four.md) explains the shared Borel partitions,
parity-confined stage construction, and two projected ML tests. Those tests
retain the original description programs, avoiding an additional compiler
length assumption for the repository's interpreter.

## Effective degree bounds

The effective refinement is also complete. It constructs a probability measure
concentrated on `KLR \ MLR` whose cylinder probabilities are **exact rational
numbers uniformly computable in the fourth jump**, and proves that a separating
sequence is Turing reducible to the fifth jump.

The unconditional entry points in
[`EffectiveSeparation.lean`](Klr/EffectiveSeparation.lean) are:

* `Klr.exists_fourthJump_computable_separating_measure`
* `Klr.exists_kolmogorovLovelandRandom_not_martinLofRandom_below_fifthJump`

The latter states:

```lean
∃ X : Klr.Cantor,
  Klr.KolmogorovLovelandRandom X ∧ ¬Klr.MartinLofRandom X ∧
  Klr.Computability.Reduces X (Klr.Computability.OracleJump.zeroJump 5)
```

`Klr.EffectiveSeparation.measure` is the actual selected measure;
`Klr.EffectiveSeparation.cylinderMass` is its exact rational cylinder function.
Its fourth-jump computability, equality with the cylinder masses, and
almost-everywhere separation are proved without construction hypotheses.

The proof selects scalar query limits in the second jump using nested c.e.
sets of positions. Two one-jump Cauchy-modulus searches give L1 names of the
limit functions and then clopen approximations in measure to their high sets.
The same high sets support ordinary computable pool searches. Fourth-jump
finite certificates select the stages, while an explicit support escape bound
makes cylinder probabilities stabilize at the cylinder's length. A proved
one-jump positive-closed-class selector supplies the fifth-jump separator.

This is a specifically selected effective version of the construction. It does
not assert that every measure obtained by the earlier arbitrary choices is
effective, or that membership in the high sets is decidable in the fourth jump.
The [effective degree-bounds note](docs/effective-degree-bounds.md) explains the
algorithms, jump count, finite search, and final selection theorem.

## Lowness implies hyperimmune-freeness

[`LownessHyperimmune.lean`](Klr/LownessHyperimmune.lean) proves the unconditional
implication

```lean
Klr.LowForKLR A → Klr.Computability.HyperimmuneFree A
```

The stronger witness theorem says that every non-hyperimmune-free oracle `A`
has an ordinary KL-random sequence which is not computably random relative
to `A`. Relative strategies use the direct oracle relativization of the same
total computable-real convention, and hyperimmune-freeness uses Mathlib's
actual `ComputableIn` relation.

The proof retains the finite horizon returned by the pool search, obtaining
one ordinary computable running-time bound for every candidate at each fixed
stage. A function escaping computable bounds selects an admissible rank where
the good short description halts within the oracle's time allowance. A total
rational martingale computable from that allowance then succeeds on every
solution of the selected blocks, while the existing stage estimates give
ordinary KL randomness almost everywhere under their law.

The [lowness note](docs/lowness-hyperimmune.md) explains the termination issue,
the stronger description budget, and the finite rational reserve construction.
The further classical implications from lowness to an arithmetical bound,
and from that bound plus hyperimmune-freeness to computability, are outside
this formalization.

## Collapse below the first jump

Section 2 of the manuscript communicated by Keshav Srinivasan is now
formalized: **for every oracle `A`, relative KL and ML randomness agree on
sequences reducible to `A'`**, under the repository's total computable-real
strategy convention. The entry point in
[`BelowFirstJump.lean`](Klr/BelowFirstJump.lean) is

```lean
Klr.kolmogorovLovelandRandomRelative_iff_martinLofRandomRelative_below_jump
```

The ordinary specialization is

```lean
Klr.kolmogorovLovelandRandom_iff_martinLofRandom_below_firstJump
```

Combining this with the effective separation gives a sequence in
`KLR \ MLR` that is below `0^(5)` and is not below `0'`, in
[`SeparationJumpBounds.lean`](Klr/SeparationJumpBounds.lean). This does not
assert comparability with `0'` in the other direction.

The development supplies genuine relative effective opens and ML tests,
computable-oracle recovery, and the proved implication `MLR^A → KLR^A → CR^A`.
It now constructs a universal relative test with oracle-computable finite
clopen stages and proves invariance of relative ML randomness under adding
or deleting finite prefixes.

The concrete adaptive split, completed in
[`FillerRandomness.lean`](Klr/FillerRandomness.lean), turns an input in
`KLR^A \ MLR^A` into a source `S` in `CR^A \ MLR^A` and a filler sequence
`Z ∈ CR^(A ⊕ S)`. Filler positions are strictly increasing, are never read by
the source scan, and are computable from `A ⊕ S`. Both sequences are
computable from `A ⊕ R`, giving `(A ⊕ S) ⊕ Z ≤ A'` whenever `R ≤ A'`.

The filler proof constructs an actual total `A`-computable KL strategy from
any successful relative filler martingale. Waiting queries read fresh source
bits with zero wagers. Bounded computations retain shorter source prefixes,
so every intended wager eventually becomes ready. Clipped rational wager
fractions ensure legality on every transcript, while the simulator preserves
the martingale's capital exactly on the intended input.

[`RelativeHighness.lean`](Klr/RelativeHighness.lean) proves the fully relative
highness implication `Y ∈ CR^A \ MLR^A → A'' ≤ (A ⊕ Y)'`. Finite stages of a
failed test give an `A ⊕ Y`-computable dominating function; an explicit weighted
clopen martingale proves domination. The degree argument computes the actual
second jump using bounded witness checks and a proved jump-limit theorem.

Applying highness to the source and then to the filler now gives
`(A ⊕ S)' ≡ A''` and **`Z ∈ MLR^(A ⊕ S)`** whenever `R ≤ A'`, in
[`FirstJumpConsequences.lean`](Klr/FirstJumpConsequences.lean). A second highness
inequality would collapse the jump of `A ⊕ S`, so the filler must be ML-random.

[`RelativeDNC.lean`](Klr/RelativeDNC.lean) proves that an `E`-ML-random `Z`
computes an `E`-DNC function from `Z` alone. One avoided level of a shifted
prefix test supplies a single program constant that avoids every diagonal
value. The single-valued oracle enumeration, its value completeness,
parameterization for each fixed oracle, and relative fixed points are proved.

[`Computability/Arslanov.lean`](Klr/Computability/Arslanov.lean) proves the
relative completeness criterion. Its c.e.-oracle approximation retains shorter
finite tables, and a check computable in the upper oracle supplies a permanent
convergence bound. Applying completeness to `E = A ⊕ S` and `C = A'` gives
`E' ≤ A'`, contradicting the proved highness inequality `A'' ≤ E'`.

The [first-jump note](docs/below-first-jump.md) explains the complete argument,
the actual oracle computation proofs, and the simplifications made during
formalization.
The other results in that manuscript are outside this development.

## Oracle computation and jump foundations

[`Klr.Computability`](Klr/Computability.lean) provides the foundations used by
the effective construction and its fourth- and fifth-jump bounds.

The development uses Mathlib's actual `RecursiveIn` relation. It includes an
oracle-program interpreter and its soundness and completeness, finite oracle
simulations, the relative halting jump, jump monotonicity and strictness, and
the arithmetical-hierarchy upper bound: a relative Sigma or Pi predicate at
level `n` is decidable in the `n`-fold jump. A total relative Sigma-one relation
has a selector computable in the same oracle.

The stage-search interface permits nonunique witnesses and searches that
diverge on malformed histories. An arbitrary semantic invariant and an
existence proof on valid histories suffice to obtain a total run computable
in the original oracle. The invariant need not itself be decidable.

The [oracle and jump note](docs/oracle-jump.md) records the exact theorem
interfaces, the extracted `tt-auto` sources, and their use in the effective
partition and measure arguments. Mathlib remains the only external dependency.

## The completed construction

The fixed Borel partitions from Lemma 3 are chosen before any stages. At each
stage, one sufficiently large rank simultaneously gives a candidate meeting
all probability estimates and a short program producing that exact affine
event. The program has only the rank, a polynomially bounded candidate index,
and a bounded horizon-advice integer as variable input. It computes the pool,
horizon, syndrome, and certificate. The global recursion preserves all earlier
supports and all previously protected finite horizons.

The main entry points are:

| Result | Checked content |
| --- | --- |
| [StagePrepared](Klr/StagePrepared.lean) | Fixes the reconstruction program before choosing a rank satisfying the candidate estimates and actual binary length budget |
| [StageOneStep](Klr/StageOneStep.lean) | Produces a concrete block, actual horizon, all four probability bounds, and a successfully evaluated short exact affine description |
| [StageRecursion](Klr/StageRecursion.lean) | Constructs coherent finite histories and their infinite diagonal sequence; protects every earlier horizon and obtains each strategy's eventual estimates |
| [StageConstruction](Klr/StageConstruction.lean) | Supplies the actual extension at every stage, removing the recursion's extension premise |
| [Separation](Klr/Separation.lean) | Proves a separating sequence, inequality of the classes, and proper inclusion of MLR in KLR |

The [stage-construction note](docs/stage-construction.md) explains the
quantifier order, finite rational computations, and the distinction between
classical global choices and the ordinary programs needed for short descriptions.

## What is implemented

| Module | Content |
| --- | --- |
| [Cantor](Klr/Cantor.lean) | Cantor space, clopen cylinders, an actual infinite product fair-coin measure, and cylinder measures |
| [EffectiveOpen](Klr/EffectiveOpen.lean) | Effectively open classes using Mathlib's `REPred`, uniform families, and equivalence with a single program recognizing pairs `(level, string)` |
| [EffectiveSearch](Klr/EffectiveSearch.lean) | Existential closure of c.e. predicates by a proved dovetailing search over witnesses and computation stages |
| [MartinLof](Klr/MartinLof.lean) | Martin-Löf tests and randomness, the standard set-based characterization, null test-failure sets, almost-everywhere randomness, and existence |
| [Betting](Klr/Betting.lean) | Total adaptive scan rules, uniformly computable real capital, fairness, unbounded-success semantics, and KL randomness implying computable randomness |
| [ComputableNonrandom](Klr/ComputableNonrandom.lean) | The uniformly effective prefix test proving every computable sequence is not ML random |
| [ScanMeasure](Klr/ScanMeasure.lean) | Exact input-space characterization of a transcript and the fair-coin transcript law |
| [FiniteMeasure](Klr/FiniteMeasure.lean) | Uniform finite-coordinate laws in bits and `ZMod 2`, exact cardinality-to-probability formulas, and disjoint-coordinate independence |
| [Affine](Klr/Affine.lean) | Affine fibers, the count `2^(m-r)` of parity-system solutions, solution fraction `2^-r`, equal-size answer fibers, and the forced-answer/rank-drop criterion |
| [AffineObservation](Klr/AffineObservation.lean) | Residual syndrome fibers after observation, equal completion counts, and the exact factor for any observed background |
| [FiniteStage](Klr/FiniteStage.lean) | Exact probability and conditional-measure identities, including zero-probability transcript events |
| [AffineBlock](Klr/AffineBlock.lean) | Actual finite supports, full unread rank, and the stage identity for old constraints and a disjoint new block |
| [AffineFamily](Klr/AffineFamily.lean) | Positive product probabilities for disjoint blocks and preservation of transcript probabilities after adding a full-unread-rank constraint |
| [StoppingTranscript](Klr/StoppingTranscript.lean) | Prefix-free stopping transcripts, countable disjoint-union transfer, and preservation of unbounded first-rank-drop tails |
| [RemainingRank](Klr/RemainingRank.lean) | Numerical remaining rank, its monotonicity, and exact identification of the stopping event with the first strict rank decrease |
| [AffineAnswer](Klr/AffineAnswer.lean) | Conditional next-answer probabilities on compatible adaptive histories, including partial rank loss: fair iff no rank drop, otherwise forced; supported by [algebra](Klr/AffineAnswerAlgebra.lean) and [measure](Klr/AffineAnswerMeasure.lean) modules |
| [NoDrop](Klr/NoDrop.lean) | Equality of old/new transcript measures restricted to no rank drop ever, for all Borel transcript events |
| [PrefixStage](Klr/PrefixStage.lean) | Actual prefix stage laws, positive conditioning events, and finite-stage telescoping for full-rank transcripts and disjoint-coordinate events |
| [BlockProduct](Klr/BlockProduct.lean) | An actual infinite probability law from proved coherent marginals, almost-sure satisfaction of every block, and exact infinite/finite transcript comparison |
| [FutureNoDrop](Klr/FutureNoDrop.lean) | Infinite/finite Borel restriction identities and first-drop tails for all blocks beyond a specified index, with separate safety and comparison-stage cutoffs |
| [BlockProductAnswer](Klr/BlockProductAnswer.lean) | Actual fair-or-forced next-bit laws under the infinite measure, including zero-mass histories in the child-cylinder identities |
| [ComputableRational](Klr/ComputableRational.lean) | Canonical rational codes, primitive recursive arithmetic, and the bridge to uniformly computable real capital |
| [PartialBetting](Klr/PartialBetting.lean) | A bounded-computation scheduler with primitive recursive fresh queries, cached answers, and liveness on every infinite partial source run |
| [PartialBettingCapital](Klr/PartialBettingCapital.lean) | Fair parity-restricted capital, exact simulation of each parity factor, and success coverage for partial rational-wager programs |
| [Normalization](Klr/Normalization.lean) | The finite telescoping estimate and the infinite bound `∑ h_t² ≤ 1/2` from Lemma 2 |
| [NormalizationSuccess](Klr/NormalizationSuccess.lean) | The full analytic damping step: a positive reserve and unbounded original capital imply unbounded normalized capital |
| [EffectiveNormalization](Klr/EffectiveNormalization.lean) | A computable rational fair approximation with reserve at least `1/4`, uniform additive error, and preserved success |
| [EffectiveNormalizationStrategy](Klr/EffectiveNormalizationStrategy.lean) | Complete strategy-level Lemma 2: same scan, positive rational capital, success preservation, and `∑ wager² ≤ 1/2` on every input |
| [EffectiveScan](Klr/EffectiveScan.lean) | Uniformly effective input events from computable conditions on adaptive transcripts |
| [MaximalInequality](Klr/MaximalInequality.lean) | The actual fair-coin bound `λ{∃ n, capital(n) > 2^m} ≤ 2^-m` for every fresh scan |
| [MLImpliesKL](Klr/MLImpliesKL.lean) | One genuine ML test covering each strategy's entire success set, and Martin-Löf randomness implying KL randomness |
| [StrategyCountability](Klr/StrategyCountability.lean) | Countability of the actual total computable-real strategy type and the almost-everywhere quantifier interchange, without an effective enumeration assumption |
| [FairForced](Klr/FairForced.lean) | Almost-sure bounded capital from fair child-cylinder probabilities and summable forced wagers, using a maximal inequality and exact product factorization |
| [BlockRandomness](Klr/BlockRandomness.lean) | The actual block-law reduction to almost-sure KL randomness and conditional separation from a genuine ML-test cover; the construction obligations remain explicit |
| [DropEvents](Klr/DropEvents.lean) | Actual per-block rank-drop events, measurability of finite-transcript functionals, and finitely many drops in every finite block |
| [EarlyLateWagers](Klr/EarlyLateWagers.lean) | Equation (11) from summable late-drop probabilities and early-wager expectations, using Borel–Cantelli and handling arbitrary finite initial exceptions |
| [HorizonAvoidance](Klr/HorizonAvoidance.lean) | Explicit finite enumeration of every query on every branch through a finite horizon, with full unread rank for supports avoiding those positions |
| [HorizonLaw](Klr/HorizonLaw.lean) | Infinite/finite equality of finite-answer distributions and horizon-functional integrals, including the actual early-wager expectation |
| [LateDropBound](Klr/LateDropBound.lean) | The actual infinite-law late-drop bound from the finite-stage partial-rank, first-drop, and Borel partition estimates |
| [StageErrorBudget](Klr/StageErrorBudget.lean) | Exact dyadic tail sums and the paper's summable `8e_j` and `4e_j` bounds |
| [StageEstimates](Klr/StageEstimates.lean) | The stage contract and the modular implication from estimates (6)–(9) plus effective description cover to separation; the completed construction supplies its hypotheses |
| [DescriptionBudget](Klr/DescriptionBudget.lean) | The summation and measure budget for plain binary program descriptions, with a genuine ML test for any uniformly c.e. family satisfying those budgets |
| [Sparse](Klr/Sparse.lean) | The finite incidence, Cauchy–Schwarz, and averaging estimates used to bound total wagers on candidate supports |
| [FiniteProbability](Klr/FiniteProbability.lean) | Actual uniform finite counting probabilities, expectations, product-sample independence, and Markov/union bounds |
| [UniformSupport](Klr/UniformSupport.lean) | Exact inclusion probabilities, intersection mean and variance, and the small-intersection tail, from [binomial counts](Klr/UniformSupportCount.lean) |
| [RandomMatrix](Klr/RandomMatrix.lean) | Exact annihilator probabilities, restricted rank-failure bounds, and uniform conditioning on full row rank, supported by [linear algebra](Klr/RandomMatrixAlgebra.lean) |
| [SampleConcentration](Klr/SampleConcentration.lean) | Exact count-generating functions, exponential tails, and simultaneous finite sampling bounds |
| [SparseCandidateList](Klr/SparseCandidateList.lean) | Lemma 4's eventual list existence, combining the [actual candidate experiment](Klr/SparseCandidate.lean) and proved [polynomial parameter bounds](Klr/SparseParameters.lean) |
| [SparseCandidateWeights](Klr/SparseCandidateWeights.lean) | The list's incidence-to-weight bridge and a rank-preserving candidate with support weight at most `(2m/M)/(1−θ) * sqrt(MC)` |
| [SparseListConstruction](Klr/SparseListConstruction.lean) | Actual partial-recursive exhaustive list construction, its full specification, and termination for every sufficiently large rank; includes the concrete-code bridge and finite verifier |
| [SparseListWeights](Klr/SparseListWeights.lean) | Direct average and rank-preserving small-weight selection for the actual executable list output, with no reverse conversion to abstract candidates |
| [PoolQuery](Klr/PoolQuery.lean) | Actual query indicators on prescribed answer space, measurable coverage fractions, and finite-horizon L1 convergence |
| [PoolWeakLimit](Klr/PoolWeakLimit.lean) | Simultaneous weak subsequences for countably many Hilbert unit-ball sequences, preserving scalar convergence and the L2 interval bounds |
| [PoolPartitionQuery](Klr/PoolPartitionQuery.lean) | Actual fixed Borel partitions from query indicators, bounded representatives, high-miss convergence, and one rational low-set margin for any finite protected prefix |
| [PoolWeighted](Klr/PoolWeighted.lean) | Actual weighted query probabilities, geometric truncation bounds, a limsup subsequence, and its preservation by the common weak-limit extraction |
| [PoolApproximationFunction](Klr/PoolApproximationFunction.lean) | Borel-event approximation and rational finite-prefix L1 approximation, with a common depth and unit-interval table values |
| [PoolAdviceMeasure](Klr/PoolAdviceMeasure.lean) | Exact identification of the three computable rational pool tests with actual fair-coin measures and integrals |
| [PoolSelection](Klr/PoolSelection.lean) | Distinct finite selections satisfying arbitrary eventual side conditions and the centered-average bound `4/M + ε` |
| [PoolAcceptance](Klr/PoolAcceptance.lean) | Actual accepted candidates at every sufficiently large pool size, from weak selection and finite-horizon convergence |
| [PoolSoundness](Klr/PoolSoundness.lean) | Every accepted pool has the required high/low error bounds, using the final weighted-coverage gap and Markov's inequality |
| [PoolConstruction](Klr/PoolConstruction.lean) | Complete Lemma 3: partitions chosen before stage parameters, rational margin and an ordinary program chosen before M, eventual halting, and exact missed-position bounds |
| [AffineCode](Klr/AffineCode.lean) | Computable right-inverse verification and exact `2^-r` event measure, with [prefix checking](Klr/AffineCodePrefix.lean) and [coverage of every affine block](Klr/AffineCodeCoverage.lean) |
| [SparseSearch](Klr/SparseSearch.lean) | Executable certificate-free full/restricted rank checks and partial-recursive certificate completion, with exact algebraic correctness and halting criteria |
| [AffineDescription](Klr/AffineDescription.lean) | An actual binary program/input interpreter, uniformly c.e. affine cylinder enumeration, and a genuine Martin-Löf test with the proved plain-description budget |
| [AffineProgramLength](Klr/AffineProgramLength.lean) | Explicit compiler length bounds and eventual rank budgets for polynomially bounded input and paired advice |
| [AffineDescriptionSeparation](Klr/AffineDescriptionSeparation.lean) | Modular separation using the implemented interpreter, instantiated by the stage estimates and actual short programs from the completed construction |
| [RelativizedPrefixInvariance](Klr/RelativizedPrefixInvariance.lean) | Relative ML randomness is invariant under adding or deleting finite prefixes and under equality of tails |
| [FiniteClopen](Klr/FiniteClopen.lean) | Exact computable rational measure of finite cylinder unions, including overlaps and repetitions |
| [TrimmedOpenStages](Klr/TrimmedOpenStages.lean) | Oracle-computable finite stages clipped to a dyadic budget; valid open sets survive clipping unchanged |
| [UniversalMartinLof](Klr/UniversalMartinLof.lean) | An actual universal relative ML test with finite stages, using [bounded enumeration](Klr/RelativeOpenStages.lean) and the [staged-test interface](Klr/StagedMartinLof.lean) |
| [AdaptiveTestRouter](Klr/AdaptiveTestRouter.lean) | Source nonrandomness, an unbounded test counter, and infinitely many unread filler positions, using the [online router](Klr/AdaptiveRouter.lean) |
| [FillerExtraction](Klr/FillerExtraction.lean) | Canonical increasing enumeration of every filler position, computability of positions in the source join, and input reductions for the filler sequence |
| [AdaptiveSplitting](Klr/AdaptiveSplitting.lean) | Concrete source and filler built from the constructed universal test, source in relative CR minus MLR, and the combined first-jump bound |
| [RelativizedRationalCapital](Klr/RelativizedRationalCapital.lean) | Positive rational capital with reserve suffices for relative computable randomness; exact legal fractional wagers |
| [FiniteSource](Klr/Computability/FiniteSource.lean) | Actual bounded oracle simulation from a finite source prefix, soundness, and persistent eventual convergence; packaged as [SourceApproximation](Klr/Computability/SourceApproximation.lean) |
| [AdaptiveFillerCoordinates](Klr/AdaptiveFillerCoordinates.lean) | Finite source caches compute their reserved filler lists, preserving indices and keeping all source queries disjoint |
| [FillerScheduler](Klr/FillerScheduler.lean) | Every transcript gives fresh source or filler queries; [computability](Klr/FillerSchedulerComputable.lean) and [fair capital](Klr/FillerSchedulerCapital.lean) make this a total relative strategy |
| [FillerSimulation](Klr/FillerSimulation.lean) | Actual cache correctness, with [progress](Klr/FillerSimulationProgress.lean) reaching every filler prefix |
| [FillerRandomness](Klr/FillerRandomness.lean) | Exact capital simulation, relative computable randomness of the filler, and the complete splitting properties needed below the first jump |
| [ClopenCapital](Klr/ClopenCapital.lean) | Exact computable conditional capital of a finite cylinder union, fairness, and eventual payout on each member |
| [ClopenSeries](Klr/ClopenSeries.lean) | A normalized computable martingale from weighted clopens, with an explicit geometric tail bound and success at arbitrarily high hits |
| [RandomnessDomination](Klr/RandomnessDomination.lean) | Test-hitting stages computable in the sequence join dominate every base-oracle-computable function |
| [JumpLimit](Klr/Computability/JumpLimit.lean) | The jump computes limits of eventually constant Boolean rows using actual relative search |
| [DoubleJumpHierarchy](Klr/Computability/DoubleJumpHierarchy.lean) | An actual relative Sigma-2 presentation of second-jump membership from finite oracle simulations |
| [Highness](Klr/Computability/Highness.lean) | A relative dominating function yields the second-jump reduction, using bounded witness checks |
| [RelativeHighness](Klr/RelativeHighness.lean) | Relative computable randomness without relative ML randomness forces a high oracle join |
| [FirstJumpConsequences](Klr/FirstJumpConsequences.lean) | The concrete source join has jump degree `A''`, and its filler is ML-random relative to that join |
| [OracleEnumeration](Klr/Computability/OracleEnumeration.lean) | A genuine single-valued universal oracle evaluator, with sound finite-table realization and value completeness |
| [OracleFixedPoint](Klr/Computability/OracleFixedPoint.lean) | Relative recursion with parameters, using the proved [per-oracle parameterizer](Klr/Computability/OracleEnumerationParameter.lean) |
| [RelativeDNC](Klr/RelativeDNC.lean) | Relative ML randomness computes DNC from the random sequence alone, via a shifted-prefix ML test |
| [CEApproximation](Klr/Computability/CEApproximation.lean) | Computations in a relatively c.e. upper oracle admit a base-oracle approximation with an upper-oracle-computable convergence bound |
| [Arslanov](Klr/Computability/Arslanov.lean) | Relative c.e. completeness from DNC, using actual self-reference and bounded jump tests |
| [BelowFirstJump](Klr/BelowFirstJump.lean) | Fully relativized KL/ML collapse below the first jump and the ordinary `0'` specialization |
| [SeparationJumpBounds](Klr/SeparationJumpBounds.lean) | A separating sequence below `0^(5)` that is not reducible to `0'` |

These definitions enforce **uniform** effectiveness. It would be incorrect to
define a Martin-Löf test merely by requiring each level separately to be
effectively open. The program-code representation is proved equivalent to the
usual uniformly effectively open formulation; it is not a restriction to a
chosen list of tests.

The only direct library dependency is **Mathlib**. The probability,
computability, and arithmetic developments are all contained in this repository
or Mathlib.

## Palomar registration

The [Palomar preparation note](docs/palomar.md) describes the independent
[Challenge](Challenge.lean), proved [Solution](Solution.lean), Comparator
configuration, and provenance metadata. The two deliberate theorem holes in
Challenge are isolated statement templates; they are not imported by the
proved library. The original separation package at commit
`df2df6c088fbc29abf5ff1ea40f8fa123ca55d7b` is registered as
[PALOMAR-2026-11-26-000060, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000060&version=1).
That registered version predates the base-four extension.

The repository is licensed under [Apache-2.0](LICENSE), as selected by its
maintainer. Cited papers and external dependencies retain their own licences.

The [finite-stage note](docs/finite-stage.md) explains the exact measure identity,
how the adaptive transcript is represented, why the countable first-drop
transfer has no finite stopping-time bound, and how no-drop equality extends
from cylinders to all Borel transcript events.

The [stage-estimates note](docs/stage-estimates.md) states the construction's
precise output contract and explains the checked reduction from those estimates
and descriptions to a separating sequence.

The [sparse-candidate note](docs/sparse-candidates.md) follows the proof of
Lemma 4 from uniform support and matrix counts through effective exhaustive
search. The [affine-description note](docs/affine-descriptions.md) explains
the concrete test, certificate completion, and program-length bounds.

The [computable-pool note](docs/computable-pools.md) follows Lemma 3 from
the fixed Borel partitions through finite advice, executable search,
eventual halting, and soundness for every accepted pool. It records the
precise quantifier order and the distinction between prescribed answer
space and adaptive input-space transcripts.

## Build and proof checks

The repository retains its original **Lean 4.36.0 / Mathlib 4.36.0** pins.
With [Elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

`Klr.lean` imports every mathematical module. The GitHub Actions workflow builds
the library and audits the transitive axioms of declarations under `Klr`.
Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed.
The proved library has no `sorry` or additional axioms. Palomar's two independent
Challenge statement templates are kept outside that library and its axiom audit.

For example, after `import Klr`, these checks expose the dependencies of several
central results:

```lean
#print axioms Klr.ae_martinLofRandom
#print axioms Klr.not_martinLofRandom_of_computable
#print axioms Klr.ScanRule.fairCoin_transcript
#print axioms Klr.Affine.forced_iff_rank_drop
#print axioms Klr.AffineBlock.finiteStage_identity
#print axioms Klr.AffineBlock.nextStageLaw_transcript
#print axioms Klr.StoppingTranscript.finiteStage_rankDropTail_preserved
#print axioms Klr.StoppingTranscript.nextStage_strictRankDropTail
#print axioms Klr.AffineAnswer.stage_next_answer_fair_iff_no_rank_drop
#print axioms Klr.NoDrop.nextStage_map_restrict_noDrop
#print axioms Klr.BlockProduct.law_inputEvent_eq_of_fullRank
#print axioms Klr.FutureNoDrop.law_firstDropAfter_of_le
#print axioms Klr.BlockProductAnswer.child_mass_of_not_forced
#print axioms Klr.PartialBetting.two_total_strategies_cover
#print axioms Klr.tsum_normalizedWager_sq_le_half
#print axioms Klr.normalization_preserves_unbounded_capital
#print axioms Klr.BettingStrategy.normalize_preserves_success
#print axioms Klr.BettingStrategy.normalize_wagers_tsum_le_half
#print axioms Klr.MartinLofRandom.kolmogorovLovelandRandom
#print axioms Klr.BettingStrategy.ae_not_succeeds_of_fair_forced
#print axioms Klr.BlockRandomness.ae_kolmogorovLovelandRandom_of_forced_summable
#print axioms Klr.EarlyLateWagers.ae_summable_forcedWager_of_bounds
#print axioms Klr.StageEstimates.ae_summable_forcedWager
#print axioms Klr.exists_separating_of_stage_estimates_and_descriptions
#print axioms Klr.SparseCandidateList.eventually_exists_goodList
#print axioms Klr.SparseListConstruction.eventually_construct_good
#print axioms Klr.PoolConstruction.exists_fixed_partitions_computable_pools
#print axioms Klr.AffineDescription.rePred_W
#print axioms Klr.AffineDescription.per_program_bound
#print axioms Klr.AffineProgramLength.eventually_programFor_pair_advice_length_budget
#print axioms Klr.exists_separating_of_stage_estimates_and_affine_programs
#print axioms Klr.StagePrepared.Prepared.to_step
#print axioms Klr.StageConstruction.exists_sequence
#print axioms Klr.exists_kolmogorovLovelandRandom_not_martinLofRandom
#print axioms Klr.martinLofRandom_ssubset_kolmogorovLovelandRandom
#print axioms Klr.BaseFour.kolmogorovLovelandRandom_pairDigits_iff
#print axioms Klr.kolmogorovLovelandRandom_even_or_odd
#print axioms Klr.exists_baseFour_random_not_binary_random
#print axioms Klr.binary_random_ssubset_baseFour_random
```

## Scope and further work

The separation theorem has no stage-estimate, reconstruction, program-length,
or effectiveness premise. The older conditional reductions remain useful as
modular APIs, and the construction now supplies their witnesses.

The remaining scope issue is a separate source-model bridge for general partial
computable-real strategies. The rational-wager partial-program development
and the total computable-real normalization are already proved, but the project
does not conflate them with such a bridge. Independent review of that convention
and of the mathematical encoding remains valuable.

The corollary `exists_not_martinLofRandom_no_partial_rational_success` already
shows that the separating sequence defeats every infinite fresh run of a
partial rational-wager source program. The outstanding bridge specifically
concerns general partial computable-real capital, not all partial strategies.

The [audit and formalization roadmap](docs/paper-audit.md) explains which parts
of the paper were checked informally, which components are already in Lean,
and how the stage construction is represented. No mathematical correction to
the paper's stage argument was needed. The formalization uses a stronger finite
wager objective and explicit exhaustive code reconstruction, with the same
required estimates and description budget.
