module

public import Klr.TimedStageCandidates
public import Klr.TimedStageReconstruction
public import Klr.StageOneStep

/-!
# A uniformly terminating reconstruction family for one stage

For each fixed history there is one ordinary reconstruction program. At
every sufficiently large rank it terminates at every candidate index, and
one candidate supplies the original four stage estimates and short ordinary
description. This is the interface needed to choose a rank at which a
non-dominated function exceeds the common running time.
-/

@[expose] public section

noncomputable section

namespace Klr.TimedStage

open Filter MeasureTheory ProbabilityTheory SparseListSearch StageCandidate StagePrepared
open scoped BigOperators ENNReal

variable {s : ℕ → BettingStrategy} {H : ℕ → Set Cantor} {old : ℕ → AffineBlock}
  {n z r : ℕ} {error η τ : ℚ} {poolProgram : Nat.Partrec.Code}

/-- Every entry in a sufficiently large returned sparse list terminates. -/
theorem all_candidates_halt
    (D : TimedStageCandidates.Data s H old n z error η τ poolProgram r)
    (q : ℕ) (hq : q < r ^ 24) :
    (TimedStageReconstruction.run (protectedRules s n) (StagePrefixCode.prefixHeader old n)
      poolProgram τ η (r, (q, 0))).Dom := by
  have hlen : D.candidates.length = r ^ 24 := by
    rw [(SparseListConstruction.construct_spec D.list_eval).1]
    simp only [SparseParameters.listSize, SparseParameters.blockSize, ← pow_mul]
  let j : Fin D.candidates.length := ⟨q, by omega⟩
  have ha := StageCandidateBridge.candidate_goodEntry D.goodPool.1.1 D.list_eval j
  obtain ⟨c, hc, _, _, _⟩ := StageSyndromeObjective.finish_halts (protectedRules s n)
    (StagePrefixCode.prefixHeader old n) D.pool D.goodPool.1.2.1 (D.candidates.get j) ha D.horizon
  have hget : D.candidates.getD q default = D.candidates.get j :=
    List.getD_eq_get D.candidates default j
  apply Part.dom_iff_mem.mpr
  refine ⟨c, TimedStageReconstruction.mem_run_of_witnesses (protectedRules s n)
    (StagePrefixCode.prefixHeader old n) poolProgram τ η
    (G := D.pool) (V := D.horizon) ?_ D.list_eval ?_⟩
  · simpa only [SparseParameters.blockSize] using D.pool_eval
  · simpa only [hget] using hc

/-- One good entry, with the retained pool horizon, gives the old stage result. -/
theorem result_of_data
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (herror : 0 < error)
    (D : TimedStageCandidates.Data s H old n z error η τ poolProgram r)
    (hz : ∀ k < n, ∀ p ∈ (old k).support, p < z)
    (e : Nat.Partrec.Code)
    (he : ∀ r q b,
      AffineDescription.run (AffineDescription.programFor e (Nat.pair r (Nat.pair q b))) =
        TimedStageReconstruction.run (protectedRules s n) (StagePrefixCode.prefixHeader old n)
          poolProgram τ η (r, (q, b)))
    (hbudget : 2 * (AffineDescription.programFor e (Nat.pair r (Nat.pair D.index.val 0))).length +
      n + 1 ≤ r) :
    ∃ R : StageOneStep.Result old n (protectedRules s n) (fun i => H i)
      error r n D.pool,
      R.program = AffineDescription.programFor e (Nat.pair r (Nat.pair D.index.val 0)) := by
  let rules := protectedRules s n
  let cs := StagePrefixCode.prefixHeader old n
  let a := D.candidates.get D.index
  have ha : GoodEntry D.pool.length (SparseParameters.supportSize r) r a :=
    StageCandidateBridge.candidate_goodEntry D.goodPool.1.1 D.list_eval D.index
  let C₀ := block D.pool.get D.goodPool.1.2.1.injective_get a ha 0
  have heq : StagePreHorizon.candidate D.goodPool.1.1 D.goodPool.1.2.1
      D.list_eval D.index 0 = C₀ :=
    StageCandidateBridge.candidate_eq_block D.goodPool.1.1 D.goodPool.1.2.1
      D.list_eval D.index ha 0
  have hnew : ∀ k < n, Disjoint (old k).support C₀.support := by
    intro k hk
    apply Finset.disjoint_left.mpr
    intro p hpold hpnew
    have hpG := StageOneStep.block_support_subset D.pool D.goodPool.1.2.1 a ha 0 hpnew
    exact (not_lt_of_ge (D.goodPool.1.2.2.1 p (List.mem_toFinset.mp hpG))) (hz k hk p hpold)
  have hwager : (∑ i : Fin rules.length, StageChoice.wagerCost (PrefixStage.law old n)
      (rules.get i) C₀) < (error : ℝ) := by
    have h := (D.scores 0).1
    rw [heq] at h
    have h' := (sum_protectedRules s n (fun i =>
      StageChoice.wagerCost (PrefixStage.law old n) (s i) C₀)).trans_lt h
    simpa only [rules, get_protectedRules] using h'
  have hhigh : (∑ i : Fin rules.length, (PrefixStage.law old n).real
      (StagePreHorizon.highMissInput (rules.get i) (H i) D.pool)) < (error : ℝ) := by
    have h' := (sum_protectedRules s n (fun i =>
      (PrefixStage.law old n).real (StagePreHorizon.highMissInput (s i) (H i) D.pool))).trans_lt
      (D.high_miss n le_rfl)
    simpa only [rules, get_protectedRules] using h'
  have hhighBy : (∑ i : Fin rules.length, (PrefixStage.law old n).real
      (TimedStageHorizon.highMissInput (rules.get i) (H i) D.pool D.horizon)) < (error : ℝ) := by
    have h' := (sum_protectedRules s n (fun i =>
      (PrefixStage.law old n).real
        (TimedStageHorizon.highMissInput (s i) (H i) D.pool D.horizon))).trans_lt
      (D.high_missBy n le_rfl)
    simpa only [rules, get_protectedRules] using h'
  have hlow : ∀ k ≤ n, (∑ i : Fin rules.length, (PrefixStage.law old k).real
      (StagePreHorizon.lowDropInput (rules.get i) (H i) C₀)) < (error : ℝ) := by
    intro k hk
    have h := (D.scores 0).2 k hk
    rw [heq] at h
    have h' := (sum_protectedRules s n (fun i =>
      (PrefixStage.law old k).real (StagePreHorizon.lowDropInput (s i) (H i) C₀))).trans_lt h
    simpa only [rules, get_protectedRules] using h'
  let := PrefixStage.law_isProbabilityMeasure old hold n
  have hpool := StageOneStep.block_support_subset D.pool D.goodPool.1.2.1 a ha 0
  obtain ⟨hpartial₂, htail⟩ := TimedStageHorizon.partial_and_tail_lt (PrefixStage.law old n)
    rules (fun i => H i) C₀ D.pool hpool D.rank_pos D.horizon hhighBy (hlow n le_rfl)
  have herrorR : (0 : ℝ) < error := by exact_mod_cast herror
  have hpartial : StageRankLimit.partialMass (PrefixStage.law old n) C₀
      (fun i : Fin rules.length => (rules.get i).normalize.scan) D.horizon <
      3 * (error : ℝ) := hpartial₂.trans (by linarith)
  have hbounds := StageOneStep.bounds_of_computed_horizon old hold n rules (fun i => H i) cs
    (StagePrefixCode.law_prefixHeader old n) D.pool D.goodPool.1.2.1 D.rank_pos a ha
    hnew hwager hhigh hlow D.horizon hpartial htail
  obtain ⟨c, hc, hvalid, hrank, hevent⟩ := StageSyndromeObjective.finish_halts
    rules cs D.pool D.goodPool.1.2.1 a ha D.horizon
  have hget : D.candidates.getD D.index.val default = a :=
    List.getD_eq_get D.candidates default D.index
  have hrun := TimedStageReconstruction.mem_run_of_witnesses rules cs poolProgram τ η
    (r := r) (q := D.index.val) (b := 0) (G := D.pool) (L := D.candidates)
    (V := D.horizon) (c := c)
    (by simpa only [SparseParameters.blockSize] using D.pool_eval) D.list_eval
    (by simpa only [hget] using hc)
  have hruns : c ∈ AffineDescription.run
      (AffineDescription.programFor e (Nat.pair r (Nat.pair D.index.val 0))) := by
    rw [he]
    exact hrun
  refine ⟨{
    block := StageOneStep.chosenBlock rules cs D.pool D.goodPool.1.2.1 a ha D.horizon
    horizon := D.horizon
    code := c
    program := AffineDescription.programFor e (Nat.pair r (Nat.pair D.index.val 0))
    valid := hvalid
    runs := hruns
    code_rank := hrank
    block_rank := rfl
    event_eq := hevent
    budget := hbudget
    support_subset := StageOneStep.block_support_subset D.pool D.goodPool.1.2.1 a ha _
    represented := by
      let y := StageSyndromeObjective.chosen rules cs D.pool a D.horizon
      exact ⟨(D.pool, SparseParameters.supportSize r, r, a, y),
        (FiniteStageData.block_encode D.pool D.goodPool.1.2.1 a ha y).1,
        (FiniteStageData.block_encode D.pool D.goodPool.1.2.1 a ha y).2, rfl⟩
    finite_cost := by
      have hf := StageOneStep.cost_lt_of_computed_horizon old hold n rules cs
        (StagePrefixCode.law_prefixHeader old n) D.pool D.goodPool.1.2.1 a ha
        hnew hwager D.horizon hpartial
      rw [StageSyndromeObjective.cost_eq_integral rules cs D.pool D.goodPool.1.2.1 a ha D.horizon
        (StageSyndromeObjective.chosen rules cs D.pool a D.horizon) 0,
        StagePrefixCode.law_prefixHeader old n] at hf
      exact hf
    bounds := hbounds }, rfl⟩

/-- One fixed program halts at every candidate of every sufficiently large
rank, and one candidate returns an actual admissible short-described stage. -/
theorem exists_eventual_result_family (s : ℕ → BettingStrategy) (H : ℕ → Set Cantor)
    (hH : ∀ i, MeasurableSet (H i))
    (hpool : TimedPool.ComputablePools (fun i => (s i).normalize.scan) H)
    (old : ℕ → AffineBlock)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) (error : ℚ) (herror : 0 < error)
    (hz : ∀ k < n, ∀ p ∈ (old k).support, p < z) :
    ∃ e : Nat.Partrec.Code, ∀ᶠ r : ℕ in atTop,
      (∀ q < r ^ 24,
        (AffineDescription.run
          (AffineDescription.programFor e (Nat.pair r (Nat.pair q 0)))).Dom) ∧
      ∃ q < r ^ 24, ∃ G : List ℕ, (∀ p ∈ G, z ≤ p) ∧
        ∃ R : StageOneStep.Result old n (protectedRules s n) (fun i => H i) error r n G,
          R.program = AffineDescription.programFor e (Nat.pair r (Nat.pair q 0)) := by
  obtain ⟨η, _, τ, _, _, poolProgram, hdata⟩ :=
    TimedStageCandidates.exists_eventual_data s H hH hpool old hold n z error herror
  obtain ⟨e, he⟩ := TimedStageReconstruction.exists_fixed_program (protectedRules s n)
    (StagePrefixCode.prefixHeader old n) poolProgram τ η
  refine ⟨e, ?_⟩
  filter_upwards [hdata, StageProgramLength.eventually_programFor_stage_budget e 0 n]
    with r hr hb
  obtain ⟨D⟩ := hr
  refine ⟨?_, D.index.val, D.index_lt, D.pool, D.goodPool.1.2.2.1, ?_⟩
  · intro q hq
    rw [he]
    exact all_candidates_halt D q hq
  · exact result_of_data hold herror D hz e he (hb D.index.val 0 D.index_lt le_rfl)

end Klr.TimedStage
