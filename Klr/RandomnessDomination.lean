module

public import Klr.StagedTestHitting
public import Klr.ClopenSeries
public import Klr.UniversalMartinLof
public import Klr.Computability.Domination

/-!
# A dominating function from computable randomness without ML randomness

For a failed universal test, select a finite covering stage at level `2*(k+1)`.
If an oracle-computable function meets or exceeds those stages arbitrarily far
out, its finite stages form a computable clopen family with summable weighted
mass. The associated computable martingale succeeds, contradicting computable
randomness. Thus the covering-stage function eventually strictly dominates
every total function computable in the base oracle.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace UniversalMartinLofTestRelative

variable {A : Oracle} {X : Cantor}

/-- Any choice of covering stages at these levels must eventually exceed each
base-oracle-computable function when the sequence is computably random. -/
theorem hittingStages_eventually_dominates (U : UniversalMartinLofTestRelative A)
    (hCR : ComputablyRandomRelative A X) {f : ℕ → ℕ}
    (hhit : ∀ k, X ∈ FiniteClopen.event (U.stage (2 * (k + 1)) (f k)))
    {g : ℕ → ℕ} (hg : ComputableIn {oracleFunction A} g) :
    ∃ N, ∀ k, N ≤ k → g k < f k := by
  by_contra! hnot
  let L : ℕ → List (List Bool) := fun k => U.stage (2 * (k + 1)) (g k)
  have hL : ComputableIn {oracleFunction A} L :=
    RelativeComputable.comp₂ U.computable_stage
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ).computableIn hg
  have hmass : ∀ k, FiniteClopen.mass (L k) ≤ (1 / 2 : ℚ) ^ (2 * (k + 1)) := by
    intro k
    exact (FiniteClopen.mass_le_dyadic_iff_measure_le _ _).mpr
      (U.stage_measure_le (2 * (k + 1)) (g k))
  have hhits : ∀ K, ∃ k, K ≤ k ∧ X ∈ FiniteClopen.event (L k) := by
    intro K
    obtain ⟨k, hk, hfg⟩ := hnot K
    exact ⟨k, hk, FiniteClopen.event_mono (U.stage_mono _ hfg) (hhit k)⟩
  exact ClopenSeries.not_computablyRandom_of_clopen_hits L hmass hL hhits hCR

/-- The join of the base oracle and a computably random but non-ML-random
sequence computes a function strictly dominating all base-oracle-computable
functions. -/
theorem exists_computableIn_strictly_dominating (U : UniversalMartinLofTestRelative A)
    (hCR : ComputablyRandomRelative A X) (hNR : ¬MartinLofRandomRelative A X) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction (join A X)} f ∧
      ∀ g : ℕ → ℕ, ComputableIn {oracleFunction A} g →
        ∃ N, ∀ k, N ≤ k → g k < f k := by
  obtain ⟨f, hf, hhit⟩ := U.exists_computableIn_evenHittingStages hNR
  exact ⟨f, hf, fun _ hg => U.hittingStages_eventually_dominates hCR hhit hg⟩

end UniversalMartinLofTestRelative

namespace ComputablyRandomRelative

/-- The dominating function is obtained from the constructed universal test,
so the conclusion has no abstract test-existence assumption. -/
theorem exists_dominating {A : Oracle} {X : Cantor}
    (hCR : ComputablyRandomRelative A X) (hNR : ¬MartinLofRandomRelative A X) :
    ∃ f : ℕ → ℕ, ComputableIn {oracleFunction (join A X)} f ∧ DominatesRelative A f := by
  obtain ⟨f, hf, hdom⟩ :=
    (universalMartinLofTestRelative A).exists_computableIn_strictly_dominating hCR hNR
  refine ⟨f, hf, fun g hg => ?_⟩
  obtain ⟨N, hN⟩ := hdom g hg
  exact ⟨N, fun k hk => Nat.le_of_lt (hN k hk)⟩

end ComputablyRandomRelative

end Klr
