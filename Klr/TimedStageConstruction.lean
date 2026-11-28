module

public import Klr.TimedStage
public import Klr.TimedProgram
public import Klr.StageRationalError

/-!
# Stages selected by a function escaping computable bounds

At each fixed history the whole finite reconstruction family has an ordinary
computable running-time bound. A non-dominated function exceeds that bound at
an admissible rank. The resulting extension retains both the original stage
estimates and a description that halts within the prescribed time.
-/

@[expose] public section

namespace Klr.TimedStageConstruction

open Filter MeasureTheory _root_.Klr.Computability

/-- An exact block description recognized within the time allowed at its rank.
The two length bounds serve different purposes: the first forces the ranks to
grow with the stage, and the second funds the rational reserve martingale. -/
def Description (g : ℕ → ℕ) (n : ℕ) (C : AffineBlock) : Prop :=
  ∃ (p : List Bool) (c : AffineCode.Data),
    FiniteStageCandidate.boundedRun p (g (AffineCode.rank c)) = some c ∧
    AffineCode.valid c = true ∧
    2 * p.length + n + 1 ≤ AffineCode.rank c ∧
    4 * p.length ≤ AffineCode.rank c ∧ AffineCode.event c = C.event

/-- Every disjoint finite history has a timed extension beyond any cutoff. -/
theorem exists_step_of_pools (s : ℕ → BettingStrategy)
    (H : ℕ → Set Cantor) (hH : ∀ i, MeasurableSet (H i))
    (hpool : TimedPool.ComputablePools (fun i => (s i).normalize.scan) H)
    {g : ℕ → ℕ} (hg : EscapesComputableBounds g)
    (old : ℕ → AffineBlock)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) (error : ℚ) (he : 0 < error) :
    ∃ C V, StageRecursion.Step s H old n z error C V ∧ Description g n C := by
  classical
  let z' := max z ((PrefixStage.prefixSupport old n).sup id + 1)
  have hz : ∀ k < n, ∀ p ∈ (old k).support, p < z' := by
    intro k hk p hp
    have hmem : p ∈ PrefixStage.prefixSupport old n :=
      (PrefixStage.mem_prefixSupport old n p).mpr ⟨k, hk, hp⟩
    have hle : p ≤ (PrefixStage.prefixSupport old n).sup id :=
      Finset.le_sup (f := id) hmem
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
  obtain ⟨e, hfamily⟩ := TimedStage.exists_eventual_result_family s H hH hpool
    old hold n z' error he hz
  have hhalts : ∀ᶠ r : ℕ in atTop,
      ∀ q < r ^ 24, (AffineDescription.run (TimedProgram.program e r q)).Dom := by
    filter_upwards [hfamily] with r hr
    exact hr.1
  obtain ⟨time, htime, hbound⟩ := TimedProgram.exists_runtime_bound e hhalts
  obtain ⟨r, ⟨hr, hrun, hquarter⟩, hfast⟩ := hg.exists_eventually
    (hfamily.and (hbound.and (TimedProgram.eventually_quarter_budget e))) htime
  obtain ⟨q, hq, G, hG, R, hprogram⟩ := hr.2
  change R.program = TimedProgram.program e r q at hprogram
  have hc : R.code ∈ FiniteStageCandidate.boundedRun R.program (g r) := by
    have hc := hrun q hq R.code (hprogram ▸ R.runs)
    rw [← hprogram] at hc
    exact TimedProgram.boundedRun_mono hfast hc
  have hstep := R.to_step hG
  refine ⟨R.block, R.horizon, { hstep with above := ?_ }, ?_⟩
  · intro p hp
    exact (le_max_left z _).trans (hstep.above p hp)
  · refine ⟨R.program, R.code, ?_, R.valid, ?_, ?_, R.event_eq⟩
    · simpa only [R.code_rank, Option.mem_def] using hc
    · simpa only [R.code_rank] using R.budget
    · rw [R.code_rank, hprogram]
      exact hquarter q hq

/-- One fixed family of Borel partitions supports every timed stage. -/
theorem exists_fixed_partitions_steps (s : ℕ → BettingStrategy)
    {g : ℕ → ℕ} (hg : EscapesComputableBounds g) :
    ∃ H : ℕ → Set Cantor, (∀ i, MeasurableSet (H i)) ∧
      ∀ old : ℕ → AffineBlock,
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ n z : ℕ, ∃ C V,
          StageRecursion.Step s H old n z (StageErrorBudget.rational n) C V ∧
            Description g n C := by
  obtain ⟨H, hH, hpool⟩ := TimedPool.exists_fixed_partitions
    (fun i => (s i).normalize.scan)
  refine ⟨H, hH, ?_⟩
  intro old hold n z
  exact exists_step_of_pools s H hH hpool hg old hold n z
    (StageErrorBudget.rational n) (StageErrorBudget.rational_pos n)

end Klr.TimedStageConstruction
