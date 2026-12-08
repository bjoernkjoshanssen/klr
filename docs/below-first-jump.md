# Toward the collapse below the first jump

This development concerns only Section 2 of the manuscript communicated by
Keshav Srinivasan, dated 7 December 2026. The target is the fully relativized
statement

$$
R\le_T A' \quad\Longrightarrow\quad
\bigl(R\in\mathrm{KLR}^A \;\Longleftrightarrow\;
R\in\mathrm{MLR}^A\bigr).
$$

For the computable empty oracle this would exclude every sequence in
`KLR \ MLR` from the degrees below `0'`. It would complement the existing
fifth-jump upper bound on a separating sequence.

**Status: the relative randomness foundations, source-routing lemmas, and
final degree obstructions are proved. The collapse theorem itself is not
yet proved.** In particular, highness, relative DNC/completeness, and the
filler simulation are not axioms of this development.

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
Exact rational checks enforce fairness and nonnegative capital even for
source oracles on which the simulated program is incorrect or divergent.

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

### Source routing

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

The principal results are:

```lean
Klr.AdaptiveSource.source_reduces
Klr.AdaptiveSource.source_computablyRandom
```

The universal-test routing rule, source nonrandomness, infinitude of fillers,
and filler computable randomness remain to be supplied. The generic source
theorems do not assume any of those properties.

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

These are direct theorems about reductions. They do not assert the
highness or completeness results needed to obtain their hypotheses.

## Remaining proof milestones

1. **A nested universal relative ML test with finite clopen stages.**
   The current relative test API gives individual tests and code coverage.
   The router needs a single universal test, effective finite stages, and
   invariance of relative ML randomness under adding or deleting a finite
   prefix.

2. **Relative highness from computable randomness without ML randomness.**
   Prove `Y ∈ CR^A \ MLR^A` implies `A'' ≤ (A ⊕ Y)'`. The manuscript gives
   a direct weighted-clopen martingale proof: failure to dominate yields an
   oracle-computable martingale, with an explicit geometric tail bound.
   The resulting dominating function must then be connected to the actual
   second jump. The existing hierarchy-to-jump upper bound alone is not
   this completeness theorem. The classical highness implication is also
   supported by Nies, Stephan, and Terwijn,
   [*Randomness, relativization and Turing degrees*, Proposition 4.1 and
   Theorem 4.2](https://www.math.ru.nl/~terwijn/publications/jslrevision.pdf).

3. **An acceptable enumeration of single-valued oracle computations.**
   The current `OracleJump.partial_table` is sufficient for halting domains
   and for relative effective opens. Arbitrary finite-prefix simulation
   codes can, however, return different values on different prefix lengths.
   They cannot be used unchanged as the single-valued diagonal enumeration
   in DNC. A genuine uniform oracle interpreter, effective parameterization,
   and a relative fixed-point theorem are needed.

4. **Relative DNC and Arslanov.**
   Prove that an `E`-ML-random sequence computes a DNC function relative to
   `E`, then prove the relative completeness criterion for a set `C` that
   is c.e. in `E` and satisfies `E ≤ C`. The finite corrections in the DNC
   proof are nonuniform constants, so the function may be computed from
   the random sequence alone. The inequality `E ≤ C` is essential to the
   stabilization-bound argument in Arslanov's theorem.

5. **The full adaptive router and assembly.**
   Obtain a source `S` in `CR^A \ MLR^A` and a filler `Z` in `CR^(A ⊕ S)`,
   with both reducible to `A ⊕ R`. The reverse reconstruction equivalence
   is unnecessary for the target theorem. Set `E = A ⊕ S`. The first
   highness application gives `A'' ≤ E'`. The second, together with the
   checked jump obstruction, forces `Z ∈ MLR^E`. DNC and Arslanov with
   `C = A'` then give the impossible reduction `E' ≤ A'`.

The main remaining costs are the oracle recursion foundations and the total
filler simulation. The collapse argument needs no additional limiting
measure or Borel partition construction. Mathlib remains the only external
library dependency.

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
#print axioms Klr.AdaptiveSource.source_computablyRandom
#print axioms Klr.AdaptiveSource.source_reduces
#print axioms Klr.Computability.OracleJump.high_join_below_jump_obstruction
```
