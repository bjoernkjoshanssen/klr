module

public import Klr.FirstJumpConsequences
public import Klr.RelativeDNC
public import Klr.RelativizedMLImpliesKL
public import Klr.Computability.Arslanov
public import Klr.Computability.JumpEnumerable

/-!
# Relative KL and ML randomness coincide below the first jump

The adaptive split of a hypothetical counterexample supplies a source join
`E = A ⊕ S` with `A'' ≤ E'` and an `E`-ML-random filler `Z` satisfying
`E ⊕ Z ≤ A'`. The filler computes an `E`-DNC function. Since `A'` is c.e.
in `E` and computes `E`, relative completeness gives `E' ≤ A'`, contradicting
jump strictness. The converse is the already proved ML-to-KL implication.

All statements use the repository's existing total fresh-scan KL convention
with computable-real capital, actual oracle reductions, and actual jumps.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability OracleJump

/-- Relative KL randomness implies relative ML randomness below the base
oracle's first jump. -/
theorem KolmogorovLovelandRandomRelative.martinLofRandom_of_reduces_jump
    {A : Oracle} {R : Cantor} (hKL : KolmogorovLovelandRandomRelative A R)
    (hR : Reduces R (jump A)) : MartinLofRandomRelative A R := by
  by_contra hNR
  let E := join A (AdaptiveSplitting.source A R)
  let Z := AdaptiveSplitting.filler hNR
  have hbound : Reduces (join E Z) (jump A) :=
    AdaptiveSplitting.source_filler_join_reduces_firstJump hNR hR
  have hEC : Reduces E (jump A) :=
    reduces_trans (reduces_join_left E Z) hbound
  have hZC : Reduces Z (jump A) :=
    reduces_trans (reduces_join_right E Z) hbound
  have hZML : MartinLofRandomRelative E Z :=
    AdaptiveSplitting.filler_martinLofRandom hKL hNR hR
  obtain ⟨f, hf, hDNC⟩ := hZML.exists_dnc
  have hce : REPredRelative E (fun n => jump A n = true) :=
    rePredRelative_jump_of_reduces (reduces_join_left A (AdaptiveSplitting.source A R))
  have hcomplete : Reduces (jump E) (jump A) :=
    Arslanov.relative_complete hEC hce (RelativeComputable.transfer hf hZC) hDNC
  exact jump_not_reduces_firstJump_of_high
    (AdaptiveSplitting.source_join_high hKL hNR) hcomplete

/-- The fully relativized collapse below the first jump. -/
theorem kolmogorovLovelandRandomRelative_iff_martinLofRandomRelative_below_jump
    {A : Oracle} {R : Cantor} (hR : Reduces R (jump A)) :
    KolmogorovLovelandRandomRelative A R ↔ MartinLofRandomRelative A R :=
  ⟨fun h => h.martinLofRandom_of_reduces_jump hR,
    fun h => h.kolmogorovLovelandRandomRelative⟩

/-- The ordinary KL-to-ML implication for sequences below the halting set. -/
theorem KolmogorovLovelandRandom.martinLofRandom_of_reduces_firstJump
    {R : Cantor} (hKL : KolmogorovLovelandRandom R)
    (hR : Reduces R (zeroJump 1)) : MartinLofRandom R := by
  have hrel : KolmogorovLovelandRandomRelative zeroOracle R :=
    (kolmogorovLovelandRandomRelative_zero_iff R).mpr hKL
  exact (martinLofRandomRelative_zeroOracle_iff R).mp
    (hrel.martinLofRandom_of_reduces_jump hR)

/-- KL and ML randomness coincide on every sequence computable in `0'`. -/
theorem kolmogorovLovelandRandom_iff_martinLofRandom_below_firstJump
    {R : Cantor} (hR : Reduces R (zeroJump 1)) :
    KolmogorovLovelandRandom R ↔ MartinLofRandom R := by
  simpa only [kolmogorovLovelandRandomRelative_zero_iff,
    martinLofRandomRelative_zeroOracle_iff] using
    (kolmogorovLovelandRandomRelative_iff_martinLofRandomRelative_below_jump
      (A := zeroOracle) hR)

/-- Every separating sequence lies outside the cone below the halting set. -/
theorem KolmogorovLovelandRandom.not_reduces_firstJump_of_not_martinLofRandom
    {R : Cantor} (hKL : KolmogorovLovelandRandom R) (hNR : ¬MartinLofRandom R) :
    ¬Reduces R (zeroJump 1) :=
  fun hR => hNR (hKL.martinLofRandom_of_reduces_firstJump hR)

end Klr
