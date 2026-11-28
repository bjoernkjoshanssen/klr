module

public import Klr.TimedPool
public import Klr.StageOneStepBounds

/-!
# The pool horizon already gives the required stage bounds

Positive remaining rank at the pool horizon forces a pool position to be
unread. Splitting by the fixed high set bounds both partial rank and the
first-drop tail, without a second unbounded horizon search.
-/

@[expose] public section

noncomputable section

namespace Klr.TimedStageHorizon

open MeasureTheory Filter PoolQuery
open scoped BigOperators

def highMissInput (s : BettingStrategy) (H : Set Cantor) (G : List ℕ) (V : ℕ) : Set Cantor :=
  s.normalize.scan.observationMap ⁻¹' TimedPool.highMissBy s.normalize.scan H G V

theorem observed_of_readsBy (B : AffineBlock) (π : ScanRule) (X : Cantor)
    (V : ℕ) (p : B.support) (hp : ReadsBy π p.val V (π.observationMap X)) :
    p ∈ B.observed π (π.transcript X V) := by
  obtain ⟨t, ht, hq⟩ := hp
  change p.val ∈ π.queriedPositions (π.transcript X V)
  unfold ScanRule.queriedPositions
  apply Finset.mem_image.mpr
  refine ⟨⟨t, by simpa using ht⟩, Finset.mem_univ _, ?_⟩
  simpa only [PoolQuery.queryAt, π.inputPrefix_observationMap,
    π.transcript_take X ht.le] using hq

theorem exists_missedBy_of_rank_pos (B : AffineBlock) (π : ScanRule)
    (G : List ℕ) (hBG : B.support ⊆ G.toFinset) (V : ℕ) (X : Cantor)
    (hr : 0 < B.remainingRank π (π.transcript X V)) :
    ∃ p ∈ G, ¬ ReadsBy π p V (π.observationMap X) := by
  by_contra! hall
  have hz := StageRankLimit.remainingRank_eq_zero_of_all_observed B π (π.transcript X V)
    (fun p => observed_of_readsBy B π X V p
      (hall p.val (List.mem_toFinset.mp (hBG p.property))))
  omega

theorem partial_subset (s : BettingStrategy) (H : Set Cantor) (B : AffineBlock)
    (G : List ℕ) (hBG : B.support ⊆ G.toFinset) (V : ℕ) :
    LateDropBound.partialEvent B s.normalize.scan V ⊆
      highMissInput s H G V ∪ StagePreHorizon.lowDropInput s H B := by
  intro X hX
  by_cases hH : s.normalize.scan.observationMap X ∈ H
  · exact Or.inl ⟨hH, exists_missedBy_of_rank_pos B s.normalize.scan G hBG V X hX.1⟩
  · apply Or.inr
    rw [StageOneStep.lowDropInput_eq]
    exact ⟨hH, StageRankLimit.droppedBy_subset_hasDrop B s.normalize.scan V
      ((StageRankLimit.mem_droppedBy_iff B s.normalize.scan V X).mpr hX.2)⟩

theorem tail_subset (s : BettingStrategy) (H : Set Cantor) (B : AffineBlock)
    (G : List ℕ) (hBG : B.support ⊆ G.toFinset) (hr : 0 < B.rank) (V : ℕ) :
    StoppingTranscript.rankDropTailEvent B s.normalize.scan V ⊆
      highMissInput s H G V ∪ StagePreHorizon.lowDropInput s H B := by
  intro X hX
  have hfull : B.UnreadFullRank s.normalize.scan (s.normalize.scan.transcript X V) := by
    obtain ⟨t, ht, hb, _⟩ := hX
    exact hb V ht
  have hdrop : X ∈ LateDropBound.hasDrop B s.normalize.scan := by
    rw [StageRankLimit.rankDropTailEvent_eq_sdiff] at hX
    exact hX.1
  by_cases hH : s.normalize.scan.observationMap X ∈ H
  · apply Or.inl
    refine ⟨hH, exists_missedBy_of_rank_pos B s.normalize.scan G hBG V X ?_⟩
    rwa [(B.unreadFullRank_iff_remainingRank _ _).mp hfull]
  · apply Or.inr
    rw [StageOneStep.lowDropInput_eq]
    exact ⟨hH, hdrop⟩

/-- The finite high-set pool bound transfers to every earlier stage law. -/
theorem highMiss_sum_lt (s : ℕ → BettingStrategy) (H : ℕ → Set Cantor)
    (hH : ∀ i, MeasurableSet (H i)) (old : ℕ → AffineBlock)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n : ℕ) {G : List ℕ} {V : ℕ} {η : ℝ}
    (hh : ∀ i < n + 1, fairCoin.real
      (TimedPool.highMissBy (s i).normalize.scan (H i) G V) < η)
    (a : ℕ) (ha : a ≤ n) :
    (∑ i : Fin (n + 1), (PrefixStage.law old a).real
      (highMissInput (s i) (H i) G V)) <
      ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (∑ k : Fin n, (old k).rank) * η := by
  have hsum : (∑ i : Fin (n + 1), fairCoin.real
      (TimedPool.highMissBy (s i).normalize.scan (H i) G V)) <
      ((n + 1 : ℕ) : ℝ) * η := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (n + 1))))
        Finset.univ_nonempty (fun i _ => hh i i.isLt)
  calc
    _ ≤ ∑ i : Fin (n + 1), (2 : ℝ) ^ (∑ k : Fin n, (old k).rank) *
        fairCoin.real (TimedPool.highMissBy (s i).normalize.scan (H i) G V) :=
      Finset.sum_le_sum fun i _ => StageChoice.prefixLaw_observationReal_le old hold n a ha
        (s i).normalize.scan _ (TimedPool.measurableSet_highMissBy _ _ (hH i) G V)
    _ = (2 : ℝ) ^ (∑ k : Fin n, (old k).rank) *
        ∑ i : Fin (n + 1), fairCoin.real
          (TimedPool.highMissBy (s i).normalize.scan (H i) G V) :=
      (Finset.mul_sum _ _ _).symm
    _ < (2 : ℝ) ^ (∑ k : Fin n, (old k).rank) * (((n + 1 : ℕ) : ℝ) * η) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _ = _ := by ring

/-- The finite horizon controls both exceptional sums with no search advice. -/
theorem partial_and_tail_lt (μ : Measure Cantor) [IsFiniteMeasure μ]
    (rules : List BettingStrategy) (H : Fin rules.length → Set Cantor)
    (B : AffineBlock) (G : List ℕ) (hBG : B.support ⊆ G.toFinset)
    (hr : 0 < B.rank) (V : ℕ) {ε : ℝ}
    (hh : (∑ i : Fin rules.length, μ.real (highMissInput (rules.get i) (H i) G V)) < ε)
    (hl : (∑ i : Fin rules.length, μ.real
      (StagePreHorizon.lowDropInput (rules.get i) (H i) B)) < ε) :
    StageRankLimit.partialMass μ B (fun i : Fin rules.length => (rules.get i).normalize.scan) V
      < 2 * ε ∧
    (∑ i : Fin rules.length, μ.real
      (StoppingTranscript.rankDropTailEvent B (rules.get i).normalize.scan V)) < 2 * ε := by
  have hbound (E : Fin rules.length → Set Cantor)
      (hE : ∀ i, E i ⊆ highMissInput (rules.get i) (H i) G V ∪
        StagePreHorizon.lowDropInput (rules.get i) (H i) B) :
      (∑ i, μ.real (E i)) < 2 * ε := by
    have hb : (∑ i, μ.real (E i)) ≤
        (∑ i, μ.real (highMissInput (rules.get i) (H i) G V)) +
        (∑ i, μ.real (StagePreHorizon.lowDropInput (rules.get i) (H i) B)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        (measureReal_mono (hE i)).trans (measureReal_union_le (μ := μ) _ _)
    linarith
  exact ⟨hbound _ (fun i => partial_subset (rules.get i) (H i) B G hBG V),
    hbound _ (fun i => tail_subset (rules.get i) (H i) B G hBG hr V)⟩

end Klr.TimedStageHorizon
