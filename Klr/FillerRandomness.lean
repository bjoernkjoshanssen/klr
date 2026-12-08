module

public import Klr.FillerSimulationProgress
public import Klr.FillerSchedulerCapital
public import Klr.RelativizedRationalCapital
public import Klr.AdaptiveSplitting

/-!
# Computable randomness of the filler relative to the source

A rational martingale using `A ⊕ S` is simulated by a total `A`-computable
nonmonotone strategy. Its source queries have zero wagers, every filler bet
is eventually executed, and capital agrees exactly at corresponding filler
prefixes. Thus a relatively KL-random input has a filler computably random
relative to the base oracle joined with its adaptive source.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace FillerSimulation

variable {A : Oracle} (U : UniversalMartinLofTestRelative A) {R : Cantor}
  (hR : ¬MartinLofRandomRelative A R)
  (r : ReservedRationalCapitalIn (join A (U.source R)))
  (P : SourceApproximation A (U.source R) r.wager)

include hR

/-- Waiting changes no capital; every completed filler bet gives the exact
martingale update on the cached filler answers. -/
theorem runCapital_eq (n : ℕ) :
    FillerScheduler.runCapital U.hit P.approx U.hit_computableIn P.computable_approx R n =
      r.value (run U R P n).2 := by
  induction n with
  | zero => simpa only [FillerScheduler.runCapital_zero, run_zero, FillerScheduler.initial]
      using r.initial.symm
  | succ n ih =>
    let s := run U R P n
    have hs : (run U R P n).2 = s.2 := rfl
    have he : run U R P (n + 1) = FillerScheduler.advance U.hit P.approx s
        (R (FillerScheduler.query U.hit P.approx s)) := run_succ U P n
    have hc : FillerScheduler.runCapital U.hit P.approx U.hit_computableIn
        P.computable_approx R (n + 1) =
        FillerScheduler.runCapital U.hit P.approx U.hit_computableIn P.computable_approx R n *
          PartialBetting.factor (FillerScheduler.wager U.hit P.approx s)
            (R (FillerScheduler.query U.hit P.approx s)) :=
      FillerScheduler.runCapital_succ U.hit P.approx U.hit_computableIn P.computable_approx R n
    rw [hc, ih, hs, he]
    cases hp : FillerScheduler.plan U.hit P.approx s with
    | none =>
      rw [FillerScheduler.wager_of_none U.hit P.approx hp]
      simp [FillerScheduler.advance, hp, PartialBetting.factor]
    | some a =>
      have hu : U.source R ∈ cylinder s.1 := by
        have hsu : s.1 = ScanRule.inputPrefix (U.source R) s.1.length :=
          (run_correct U hR P n).1
        rw [hsu]
        exact ScanRule.mem_cylinder_inputPrefix _ _
      have ha := ((FillerScheduler.plan_spec U.hit P.approx s a.1 a.2).mp hp).2
      have hw : a.2 = r.wager s.2 := P.sound hu ha
      have hwa : |a.2| ≤ 1 := by rw [hw]; exact r.abs_wager_le_one s.2
      rw [FillerScheduler.wager_of_plan_of_abs_le U.hit P.approx hp hwa, hw]
      simp only [FillerScheduler.advance, hp]
      have hupt := r.update s.2 (R (FillerScheduler.query U.hit P.approx s))
      simpa only [PartialBetting.factor, answerSign] using hupt.symm

theorem runCapital_eq_prefix (n : ℕ) :
    FillerScheduler.runCapital U.hit P.approx U.hit_computableIn P.computable_approx R n =
      r.value (ScanRule.inputPrefix (U.filler hR) (run U R P n).2.length) := by
  exact (runCapital_eq U hR r P n).trans
    (congrArg r.value (run_correct U hR P n).2)

/-- Unbounded capital on the filler gives a successful total relative KL strategy. -/
theorem strategy_succeeds (hr : r.Succeeds (U.filler hR)) :
    (FillerScheduler.strategy U.hit P.approx U.hit_computableIn
      P.computable_approx).Succeeds R := by
  intro B
  obtain ⟨k, hk⟩ := hr B
  obtain ⟨n, hn⟩ := reaches_filler_count U hR P k
  refine ⟨n, ?_⟩
  change B < (FillerScheduler.runCapital U.hit P.approx U.hit_computableIn
    P.computable_approx R n : ℝ)
  rw [runCapital_eq_prefix U hR r P, hn]
  exact hk

end FillerSimulation

namespace UniversalMartinLofTestRelative

variable {A : Oracle} (U : UniversalMartinLofTestRelative A) {R : Cantor}

/-- The filler is computably random relative to the base oracle and the source. -/
theorem filler_computablyRandom (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) :
    ComputablyRandomRelative (join A (U.source R)) (U.filler hNR) := by
  apply (computablyRandomRelative_iff_no_reserved_rational _ _).mpr
  intro r hr
  let P := SourceApproximation.of_computableIn r.computable_wager
  exact hKL (FillerScheduler.strategy U.hit P.approx U.hit_computableIn P.computable_approx)
    (FillerSimulation.strategy_succeeds U hNR r P hr)

end UniversalMartinLofTestRelative

namespace AdaptiveSplitting

variable {A : Oracle} {R : Cantor}

/-- Relative filler randomness for the concrete universal-test construction. -/
theorem filler_computablyRandom (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) :
    ComputablyRandomRelative (join A (source A R)) (filler hNR) :=
  (universalMartinLofTestRelative A).filler_computablyRandom hKL hNR

/-- The completed randomness and degree conclusions of the adaptive splitting lemma. -/
theorem source_filler_randomness (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) :
    ComputablyRandomRelative A (source A R) ∧
    ¬MartinLofRandomRelative A (source A R) ∧
    ComputablyRandomRelative (join A (source A R)) (filler hNR) ∧
    Reduces (join (join A (source A R)) (filler hNR)) (join A R) :=
  ⟨source_computablyRandom hKL, source_not_martinLofRandom hNR,
    filler_computablyRandom hKL hNR, source_filler_join_reduces_input hNR⟩

/-- The adaptive split with exactly the properties used by the later degree argument. -/
theorem exists_source_filler (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) :
    ∃ S Z : Cantor, ComputablyRandomRelative A S ∧ ¬MartinLofRandomRelative A S ∧
      ComputablyRandomRelative (join A S) Z ∧
      Reduces (join (join A S) Z) (join A R) :=
  ⟨source A R, filler hNR, source_filler_randomness hKL hNR⟩

/-- Under the input's first-jump bound, the source and random filler stay below it. -/
theorem exists_source_filler_below_firstJump (hKL : KolmogorovLovelandRandomRelative A R)
    (hNR : ¬MartinLofRandomRelative A R) (hR : Reduces R (OracleJump.jump A)) :
    ∃ S Z : Cantor, ComputablyRandomRelative A S ∧ ¬MartinLofRandomRelative A S ∧
      ComputablyRandomRelative (join A S) Z ∧
      Reduces (join (join A S) Z) (OracleJump.jump A) :=
  ⟨source A R, filler hNR, source_computablyRandom hKL, source_not_martinLofRandom hNR,
    filler_computablyRandom hKL hNR, source_filler_join_reduces_firstJump hNR hR⟩

end AdaptiveSplitting

end Klr
