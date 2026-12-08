module

public import Klr.UniversalMartinLof
public import Klr.FillerExtraction

/-!
# The source side of the adaptive splitting construction

All routing data here use the explicitly constructed universal relative test.
A relatively KL-random, non-ML-random input has a relatively computably random,
non-ML-random source and infinitely many filler bits in increasing physical
order. Both extracted sequences are computable from the base oracle joined
with the input. The filler coordinates are computable even from the base
oracle joined with the source alone, and none is read by the source scan.

The remaining splitting assertion, computable randomness of the filler
relative to the source join, requires the separate total betting simulation.
-/

@[expose] public section

namespace Klr.AdaptiveSplitting

open _root_.Klr.Computability

/-- The concrete source obtained from the constructed universal test. -/
noncomputable def source (A : Oracle) (R : Cantor) : Cantor :=
  (universalMartinLofTestRelative A).source R

/-- Physical coordinates of the concrete source. -/
noncomputable def sourcePosition (A : Oracle) (R : Cantor) (n : ℕ) : ℕ :=
  (universalMartinLofTestRelative A).sourcePosition R n

/-- All coordinates designated as fillers by the concrete router. -/
noncomputable def fillerPositions (A : Oracle) (R : Cantor) : Set ℕ :=
  (universalMartinLofTestRelative A).fillerPositions R

/-- The kth filler coordinate, which exists for every nonrandom input. -/
noncomputable def fillerPosition {A : Oracle} {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : ℕ → ℕ :=
  (universalMartinLofTestRelative A).fillerPosition hR

/-- The actual filler sequence in increasing physical order. -/
noncomputable def filler {A : Oracle} {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : Cantor :=
  (universalMartinLofTestRelative A).filler hR

variable {A : Oracle} {R : Cantor}

theorem source_apply (A : Oracle) (R : Cantor) (n : ℕ) :
    source A R n = R (sourcePosition A R n) :=
  (universalMartinLofTestRelative A).source_apply R n

theorem sourcePosition_strictMono (A : Oracle) (R : Cantor) :
    StrictMono (sourcePosition A R) :=
  (universalMartinLofTestRelative A).sourcePosition_strictMono R

theorem source_reduces (A : Oracle) (R : Cantor) :
    Reduces (source A R) (join A R) :=
  (universalMartinLofTestRelative A).source_reduces R

theorem source_computablyRandom (hR : KolmogorovLovelandRandomRelative A R) :
    ComputablyRandomRelative A (source A R) :=
  (universalMartinLofTestRelative A).source_computablyRandom hR

theorem source_not_martinLofRandom (hR : ¬MartinLofRandomRelative A R) :
    ¬MartinLofRandomRelative A (source A R) :=
  (universalMartinLofTestRelative A).source_not_martinLofRandom hR

theorem infinite_fillerPositions (hR : ¬MartinLofRandomRelative A R) :
    (fillerPositions A R).Infinite :=
  (universalMartinLofTestRelative A).infinite_fillerPositions hR

theorem fillerPosition_strictMono (hR : ¬MartinLofRandomRelative A R) :
    StrictMono (fillerPosition hR) :=
  (universalMartinLofTestRelative A).fillerPosition_strictMono hR

theorem range_fillerPosition (hR : ¬MartinLofRandomRelative A R) :
    Set.range (fillerPosition hR) = fillerPositions A R :=
  (universalMartinLofTestRelative A).range_fillerPosition hR

theorem fillerPosition_ne_sourcePosition (hR : ¬MartinLofRandomRelative A R) (k n : ℕ) :
    fillerPosition hR k ≠ sourcePosition A R n :=
  (universalMartinLofTestRelative A).fillerPosition_ne_sourcePosition hR k n

theorem fillerPosition_computableIn_source (hR : ¬MartinLofRandomRelative A R) :
    ComputableIn {oracleFunction (join A (source A R))} (fillerPosition hR) :=
  (universalMartinLofTestRelative A).fillerPosition_computableIn hR

theorem filler_apply (hR : ¬MartinLofRandomRelative A R) (k : ℕ) :
    filler hR k = R (fillerPosition hR k) := rfl

theorem filler_reduces (hR : ¬MartinLofRandomRelative A R) :
    Reduces (filler hR) (join A R) :=
  (universalMartinLofTestRelative A).filler_reduces hR

/-- The join bound needed later in the highness/completeness contradiction. -/
theorem source_filler_join_reduces_input (hR : ¬MartinLofRandomRelative A R) :
    Reduces (join (join A (source A R)) (filler hR)) (join A R) :=
  join_reduces (join_reduces (reduces_join_left A R) (source_reduces A R)) (filler_reduces hR)

/-- The input's first-jump bound passes to the source oracle joined with the fillers. -/
theorem source_filler_join_reduces_firstJump (hNR : ¬MartinLofRandomRelative A R)
    (hR : Reduces R (OracleJump.jump A)) :
    Reduces (join (join A (source A R)) (filler hNR)) (OracleJump.jump A) :=
  reduces_trans (source_filler_join_reduces_input hNR)
    (join_reduces (OracleJump.reduces_jump A) hR)

/-- Checked source-side output of the actual universal-test construction.
The filler randomness assertion is deliberately absent. -/
theorem source_filler_spec (hKL : KolmogorovLovelandRandomRelative A R)
    (hML : ¬MartinLofRandomRelative A R) :
    ComputablyRandomRelative A (source A R) ∧
    ¬MartinLofRandomRelative A (source A R) ∧
    Reduces (join (join A (source A R)) (filler hML)) (join A R) ∧
    StrictMono (fillerPosition hML) ∧
    (fillerPositions A R).Infinite ∧
    (∀ k n, fillerPosition hML k ≠ sourcePosition A R n) :=
  ⟨source_computablyRandom hKL, source_not_martinLofRandom hML,
    source_filler_join_reduces_input hML, fillerPosition_strictMono hML,
    infinite_fillerPositions hML, fillerPosition_ne_sourcePosition hML⟩

end Klr.AdaptiveSplitting
