module

public import Klr.PoolConstruction

/-!
# Ordinary pool programs retaining their finite horizon

The original search already returns a pool and a horizon. Retaining the
second component gives a finite-horizon high-set estimate as well as the
original eventual coverage bounds. The program is fixed before its input.
-/

@[expose] public section

namespace Klr.TimedPool

open MeasureTheory Filter PoolAdvice PoolQuery
open scoped Topology BigOperators symmDiff

/-- The high-set points missing a pool position by the supplied horizon. -/
def highMissBy (π : ScanRule) (H : Set Cantor) (G : List ℕ) (V : ℕ) : Set Cantor :=
  {Z | Z ∈ H ∧ ∃ b ∈ G, ¬ ReadsBy π b V Z}

theorem measurableSet_highMissBy (π : ScanRule) (H : Set Cantor)
    (hH : MeasurableSet H) (G : List ℕ) (V : ℕ) :
    MeasurableSet (highMissBy π H G V) := by
  have he : highMissBy π H G V = H ∩ ⋃ b ∈ G, {Z | ReadsBy π b V Z}ᶜ := by
    ext Z
    simp [highMissBy]
  rw [he]
  exact hH.inter (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    (measurableSet_readsBy π b V).compl)

theorem readFractionBy_lt_one_of_missed (π : ScanRule) (G : Finset ℕ)
    (V : ℕ) (Z : Cantor) (h : ∃ b ∈ G, ¬ ReadsBy π b V Z) :
    readFractionBy π G V Z < 1 := by
  classical
  obtain ⟨b, hb, hmiss⟩ := h
  have hc : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
  unfold readFractionBy
  apply (div_lt_iff₀ hc).mpr
  have hs : (∑ a ∈ G, indicatorBy π a V Z) < ∑ _a ∈ G, (1 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro a _
      exact (indicatorBy_bounds π a V Z).2
    · exact ⟨b, hb, by simp [indicatorBy, hmiss]⟩
  simpa using hs

/-- The stronger contract carries the original pool facts and the horizon. -/
def Good (π : ℕ → ScanRule) (H : ℕ → Set Cantor) (ℓ : ℕ) (η : ℝ)
    (z : ℕ) (τ : ℚ) (M : ℕ) (C : Candidate) : Prop :=
  PoolConstruction.GoodPool π H ℓ η z τ M C.1 ∧
    ∀ i < ℓ, fairCoin.real (highMissBy (π i) (H i) C.1 C.2) < η

/-- One ordinary program, chosen before the varying pool size. -/
def ComputablePools (π : ℕ → ScanRule) (H : ℕ → Set Cantor) : Prop :=
  ∀ (ℓ : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧
      ∃ e : Nat.Partrec.Code, ∀ᶠ M : ℕ in atTop,
        ∃ C : Candidate, encodeCandidate C ∈ e.eval M ∧ Good π H ℓ η z τ M C

namespace FixedParameters

variable {π : ℕ → ScanRule} {a : ℕ → ℕ} {Q : Pool.QueryPartition π a}
  {ℓ : ℕ} {η : ℝ} {z : ℕ} (P : PoolAdvice.FixedParameters Q ℓ η z)

theorem good_of_accepted {M : ℕ} {C : Candidate}
    (h : Accepted P.rules P.advice M C) : Good π Q.high ℓ η z P.margin M C := by
  refine ⟨PoolConstruction.FixedParameters.goodPool_of_accepted P h, ?_⟩
  intro i hi
  have hπ : ∀ i < P.rules.length, P.rules[i]? = some (π i) := by
    intro i hi
    exact P.getElem?_rules (by simpa only [P.length_rules] using hi)
  have hi' : i < P.advice.protectedCount := by rwa [P.protected_eq]
  have hfinite := PoolSoundness.high_failure_lt
    (fun Z => le_refl (readFractionBy (π i) C.1.toFinset C.2 Z))
    (P.high_approx i hi) ((h.measure_spec π hπ P.protected_le_length).1 i hi')
  apply lt_of_le_of_lt (measureReal_mono (μ := fairCoin) ?_) (hfinite.trans P.high_budget)
  intro Z hZ
  refine ⟨hZ.1, readFractionBy_lt_one_of_missed (π i) C.1.toFinset C.2 Z ?_⟩
  obtain ⟨b, hb, hm⟩ := hZ.2
  exact ⟨b, List.mem_toFinset.mpr hb, hm⟩

theorem exists_eventual_program
    (ha : Tendsto Q.position atTop atTop)
    (hp : Tendsto (Pool.weightedQueryProbability π ∘ Q.position) atTop
      (𝓝 (Pool.weightedQueryLimsup π))) :
    ∃ e : Nat.Partrec.Code, ∀ᶠ M : ℕ in atTop,
      ∃ C : Candidate, encodeCandidate C ∈ e.eval M ∧ Good π Q.high ℓ η z P.margin M C := by
  obtain ⟨e, he⟩ := exists_search_program P.rules P.advice
  refine ⟨e, ?_⟩
  filter_upwards [PoolConstruction.FixedParameters.eventually_accepted P ha hp] with M hM
  obtain ⟨C, hC⟩ := Part.dom_iff_mem.mp ((search_dom_iff P.rules P.advice M).mpr hM)
  refine ⟨C, ?_, good_of_accepted P (search_spec hC)⟩
  rw [he]
  exact Part.mem_map encodeCandidate hC

end FixedParameters

/-- Fixed measurable partitions admit ordinary pair-producing pool programs. -/
theorem exists_fixed_partitions (π : ℕ → ScanRule) :
    ∃ H : ℕ → Set Cantor, (∀ i, MeasurableSet (H i)) ∧ ComputablePools π H := by
  obtain ⟨a, Q, ha, hp, _⟩ := Pool.exists_weighted_queryPartition π
  refine ⟨Q.high, Q.measurableSet_high, ?_⟩
  intro ℓ η hη z
  obtain ⟨P⟩ := exists_fixedParameters Q ℓ hη z
  exact ⟨P.margin, P.margin_pos, P.margin_lt_quarter,
    FixedParameters.exists_eventual_program P ha hp⟩

end Klr.TimedPool
