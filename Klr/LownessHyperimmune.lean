module

public import Klr.TimedStageRecursion
public import Klr.TimedAffineMartingale
public import Klr.StageEnumeration

/-!
# Lowness for KL randomness implies hyperimmune-freeness

If an oracle computes a function escaping every ordinary computable bound,
the timed stage construction produces an ordinary KL-random sequence on
which a total rational martingale computable from that oracle succeeds.
Consequently every oracle low for KL randomness is hyperimmune-free.

The relative KL convention is the direct relativization of the repository's
total fresh scans and uniformly computable real capital. This theorem does
not assume any lowness implication for Martin-Löf randomness or any
arithmetical bound on the oracle.
-/

@[expose] public section

namespace Klr

open MeasureTheory _root_.Klr.Computability

/-- A non-dominated time allowance admits an ordinary KL-random input with
short descriptions that are recognized within that allowance. -/
theorem exists_kolmogorovLovelandRandom_timed_descriptions
    {g : ℕ → ℕ} (hg : EscapesComputableBounds g) :
    ∃ X : Cantor, KolmogorovLovelandRandom X ∧ TimedAffineMartingale.Descriptions g X := by
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective
  obtain ⟨H, hH, hstep⟩ := TimedStageConstruction.exists_fixed_partitions_steps s hg
  obtain ⟨B, V, hdis, hest, hdesc⟩ :=
    TimedStageRecursion.exists_sequence s H g hstep hH
  have hrandom : ∀ᵐ X ∂BlockProduct.law B hdis, KolmogorovLovelandRandom X := by
    apply ae_kolmogorovLovelandRandom_of_stage_estimates B hdis V
    intro t
    obtain ⟨i, rfl⟩ := hs t
    exact ⟨H i, i, hest i⟩
  have hboth : ∀ᵐ X ∂BlockProduct.law B hdis,
      KolmogorovLovelandRandom X ∧ TimedAffineMartingale.Descriptions g X := by
    filter_upwards [hrandom, BlockProduct.ae_all_blocks B hdis] with X hX hblocks
    refine ⟨hX, fun n => ?_⟩
    obtain ⟨p, c, hrun, hc, hbudget, hquarter, hevent⟩ := hdesc n
    exact ⟨p, c, hrun, hc, hbudget, hquarter, hevent.symm ▸ hblocks n⟩
  exact hboth.exists

/-- Every non-hyperimmune-free oracle computes a monotone martingale
succeeding on some ordinary KL-random sequence. -/
theorem exists_kolmogorovLovelandRandom_not_computablyRandomRelative
    {A : Oracle} (hA : ¬ HyperimmuneFree A) :
    ∃ X : Cantor, KolmogorovLovelandRandom X ∧ ¬ ComputablyRandomRelative A X := by
  obtain ⟨g, hg, hescape⟩ := (not_hyperimmuneFree_iff A).mp hA
  obtain ⟨X, hX, hdesc⟩ := exists_kolmogorovLovelandRandom_timed_descriptions hescape
  exact ⟨X, hX, TimedAffineMartingale.not_computablyRandomRelative_of_descriptions hg hdesc⟩

/-- Preserving even computable randomness of all ordinary KL-random inputs
forces the oracle to be hyperimmune-free. -/
theorem hyperimmuneFree_of_klr_implies_computablyRandomRelative
    {A : Oracle}
    (hA : ∀ X : Cantor, KolmogorovLovelandRandom X → ComputablyRandomRelative A X) :
    HyperimmuneFree A := by
  by_contra h
  obtain ⟨X, hX, hnX⟩ := exists_kolmogorovLovelandRandom_not_computablyRandomRelative h
  exact hnX (hA X hX)

/-- Every oracle low for KL randomness is hyperimmune-free. -/
theorem LowForKLR.hyperimmuneFree {A : Oracle} (hA : LowForKLR A) :
    HyperimmuneFree A :=
  hyperimmuneFree_of_klr_implies_computablyRandomRelative
    (fun _ hX => hA.computablyRandomRelative hX)

/-- The requested implication, with all construction premises discharged. -/
theorem lowForKLR_implies_hyperimmuneFree (A : Oracle) :
    LowForKLR A → HyperimmuneFree A := LowForKLR.hyperimmuneFree

end Klr
