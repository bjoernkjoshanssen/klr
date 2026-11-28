module

public import Klr.TimedStageHorizon
public import Klr.StageCandidateBridge

/-!
# Good candidates at every sufficiently large rank with the pool horizon
-/

@[expose] public section

noncomputable section

namespace Klr.TimedStageCandidates

open Filter MeasureTheory StageChoice StagePreHorizon SparseListSearch
open scoped BigOperators Topology

/-- Actual outputs of one fixed pool program and the sparse-list search. -/
structure Data (s : ℕ → BettingStrategy) (H : ℕ → Set Cantor)
    (old : ℕ → AffineBlock) (n z : ℕ) (error η τ : ℚ)
    (poolProgram : Nat.Partrec.Code) (r : ℕ) where
  pool : List ℕ
  horizon : ℕ
  candidates : CodeList
  goodPool : TimedPool.Good (fun i => (s i).normalize.scan)
    H (n + 1) (η : ℝ) z τ (SparseParameters.blockSize r) (pool, horizon)
  list_eval : candidates ∈ SparseListConstruction.construct τ η r
  pool_eval : PoolAdvice.encodeCandidate (pool, horizon) ∈
    poolProgram.eval (SparseParameters.blockSize r)
  index : Fin candidates.length
  rank_pos : 0 < r
  index_lt : index.val < r ^ 24
  high_miss : ∀ a ≤ n, (∑ i : Fin (n + 1),
    (PrefixStage.law old a).real (StagePreHorizon.highMissInput (s i) (H i) pool)) < error
  high_missBy : ∀ a ≤ n, (∑ i : Fin (n + 1),
    (PrefixStage.law old a).real (TimedStageHorizon.highMissInput
      (s i) (H i) pool horizon)) < error
  scores : ∀ y : Fin r → ZMod 2,
    (∑ i : Fin (n + 1), wagerCost (PrefixStage.law old n) (s i)
      (candidate goodPool.1.1 goodPool.1.2.1 list_eval index y)) < error ∧
    ∀ a ≤ n, (∑ i : Fin (n + 1), (PrefixStage.law old a).real
      (StagePreHorizon.lowDropInput (s i) (H i)
        (candidate goodPool.1.1 goodPool.1.2.1 list_eval index y))) < error

/-- The pair-producing pool program is fixed before the trial rank varies. -/
theorem exists_eventual_data (s : ℕ → BettingStrategy) (H : ℕ → Set Cantor)
    (hH : ∀ i, MeasurableSet (H i))
    (hpool : TimedPool.ComputablePools (fun i => (s i).normalize.scan) H)
    (old : ℕ → AffineBlock)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) (error : ℚ) (herror : 0 < error) :
    ∃ η : ℚ, 0 < η ∧ ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
      ∃ e : Nat.Partrec.Code, ∀ᶠ r : ℕ in atTop,
        Nonempty (Data s H old n z error η τ e r) := by
  let ε : ℝ := error
  have hε : 0 < ε := by
    change (0 : ℝ) < (error : ℝ)
    exact_mod_cast herror
  let d : ℝ := (2 : ℝ) ^ (∑ k : Fin n, (old k).rank)
  let c : ℝ := ((n + 1 : ℕ) : ℝ) * d
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨η, hη0, hηsmall⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (4 * c) by positivity)
  have hη : (0 : ℚ) < η := by exact_mod_cast hη0
  have hsmall : c * (η : ℝ) < ε / 4 := by
    have ht := (lt_div_iff₀ (show (0 : ℝ) < 4 * c by positivity)).mp hηsmall
    nlinarith
  have hbudget : c * ((η : ℝ) + η) < ε / 2 := by nlinarith
  have hhigh : c * (η : ℝ) < ε := hsmall.trans (by linarith)
  obtain ⟨τ, hτ, hτquarter, e, he⟩ := hpool (n + 1) (η : ℝ) hη0 z
  refine ⟨η, hη, τ, hτ, hτquarter, e, ?_⟩
  have hpools := StagePreHorizon.tendsto_blockSize_nat.eventually he
  have hlists := SparseListConstruction.eventually_construct_good τ η hτ hη
  have hwager := StageWeights.eventually_family_supportWager_bound_lt (n + 1)
    (show 0 < ε / 2 by positivity)
  filter_upwards [hpools, hlists, hwager, eventually_ge_atTop 1] with r hpr hlr hwr hr
  obtain ⟨⟨G, V⟩, hGeval, hG⟩ := hpr
  obtain ⟨L, hL, hgood⟩ := hlr
  have hrpos : 0 < r := hr
  have hJ : 0 < SparseParameters.listSize r := by
    unfold SparseParameters.listSize SparseParameters.blockSize
    positivity
  let := PrefixStage.law_isProbabilityMeasure old hold n
  obtain ⟨q, hq⟩ := exists_candidate_joint_bound_of_goodPool (PrefixStage.law old n)
    hgood hJ hη.le s H (fun i _ => hH i) (η : ℝ) hG.1 (fun _ _ => 0) hd.le
  have hscore : (∑ i : Fin (n + 1),
      (wagerCost (PrefixStage.law old n) (s i) (candidate hG.1.1 hG.1.2.1 hL q 0) +
        d * lowDropCost (H i)ᶜ (s i) (candidate hG.1.1 hG.1.2.1 hL q 0))) < ε := by
    apply lt_of_le_of_lt hq
    rw [StageWeights.polynomial_supportWager_bound_eq]
    dsimp [c] at hbudget
    nlinarith
  refine ⟨{
    pool := G
    horizon := V
    candidates := L
    goodPool := hG
    list_eval := hL
    pool_eval := hGeval
    index := q
    rank_pos := hrpos
    index_lt := ?_
    high_miss := ?_
    high_missBy := ?_
    scores := ?_ }⟩
  · have hlen : L.length = r ^ 24 := by
      rw [hgood.1]
      simp only [SparseParameters.listSize, SparseParameters.blockSize, ← pow_mul]
    exact q.isLt.trans_eq hlen
  · intro a ha
    exact (highMiss_sum_lt_of_goodPool s H hH old hold n hG.1 a ha).trans hhigh
  · intro a ha
    exact (TimedStageHorizon.highMiss_sum_lt s H hH old hold n hG.2 a ha).trans hhigh
  · intro y
    apply sums_lt_of_joint_score s H hH old hold n
    exact hscore

end Klr.TimedStageCandidates
