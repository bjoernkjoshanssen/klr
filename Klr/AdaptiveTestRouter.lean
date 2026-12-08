module

public import Klr.AdaptiveRouter
public import Klr.StagedMartinLof
public import Klr.FiniteClopen
public import Klr.RelativizedPrefixInvariance

/-!
# Routing a non-ML-random input through a universal test

The actual finite stages of a universal relative test provide the online
checks. If the extracted source were ML-random, its counter would stabilize,
and source and input would have equal tails after finite prefixes. Thus a
nonrandom input has a nonrandom source. Universality then makes every test
level eventually trigger, yielding infinitely many unread filler positions.
-/

@[expose] public section

namespace Klr.UniversalMartinLofTestRelative

open _root_.Klr.Computability

variable {A : Oracle}

/-- At source time `v.length`, check the current level using that finite stage. -/
def hit (U : UniversalMartinLofTestRelative A) (j : ℕ) (v : List Bool) : Bool :=
  FiniteClopen.covered (U.stage j v.length) v

theorem hit_computableIn (U : UniversalMartinLofTestRelative A) :
    ComputableIn₂ {oracleFunction A} U.hit := by
  have hi : Primrec (fun p : ℕ × List Bool => (p.1, p.2.length)) :=
    Primrec.fst.pair (Primrec.list_length.comp Primrec.snd)
  have hs := RelativeComputable.comp
    (f := fun p : ℕ × ℕ => U.stage p.1 p.2)
    (g := fun p : ℕ × List Bool => (p.1, p.2.length)) U.computable_stage hi.computableIn
  exact RelativeComputable.comp₂ (f := FiniteClopen.covered)
    (g := fun p : ℕ × List Bool => U.stage p.1 p.2.length)
    (h := fun p : ℕ × List Bool => p.2)
    FiniteClopen.covered_primrec.computableIn₂ hs ComputableIn.snd

/-- A passed finite check is a genuine membership witness for its test level. -/
theorem hit_sound (U : UniversalMartinLofTestRelative A) (S : Cantor) (j n : ℕ)
    (hh : U.hit j (ScanRule.inputPrefix S n) = true) : S ∈ U.test.level j := by
  unfold hit at hh
  rw [ScanRule.length_inputPrefix, FiniteClopen.covered_iff] at hh
  obtain ⟨s, hs, hp⟩ := hh
  have hlen : s.length ≤ n := by
    have h := congrArg List.length hp
    simp only [List.length_take, ScanRule.length_inputPrefix] at h
    omega
  rw [PoolAdvice.inputPrefix_take S hlen] at hp
  exact (U.mem_level_iff j S).mpr ⟨n, s, hs,
    (PoolAdvice.inputPrefix_eq_iff_mem_cylinder S s.length s rfl).mp hp⟩

/-- A level membership witness is seen at every sufficiently long source prefix. -/
theorem hit_eventually (U : UniversalMartinLofTestRelative A) (S : Cantor) (j : ℕ)
    (hS : S ∈ U.test.level j) :
    ∃ N, ∀ n ≥ N, U.hit j (ScanRule.inputPrefix S n) = true := by
  obtain ⟨t, s, hs, hmem⟩ := (U.mem_level_iff j S).mp hS
  refine ⟨max t s.length, fun n hn => ?_⟩
  have ht : t ≤ n := (le_max_left t s.length).trans hn
  have hl : s.length ≤ n := (le_max_right t s.length).trans hn
  unfold hit
  rw [ScanRule.length_inputPrefix, FiniteClopen.covered_iff]
  refine ⟨s, U.stage_mono j ht hs, ?_⟩
  rw [PoolAdvice.inputPrefix_take S hl]
  exact (PoolAdvice.inputPrefix_eq_iff_mem_cylinder S s.length s rfl).mpr hmem

/-- The source extracted by following the universal test's pending level. -/
def source (U : UniversalMartinLofTestRelative A) (R : Cantor) : Cantor :=
  AdaptiveRouter.source U.hit U.hit_computableIn R

/-- Physical location of the source bit at time `n`. -/
def sourcePosition (U : UniversalMartinLofTestRelative A) (R : Cantor) (n : ℕ) : ℕ :=
  n + AdaptiveRouter.counter U.hit (U.source R) n

theorem source_apply (U : UniversalMartinLofTestRelative A) (R : Cantor) (n : ℕ) :
    U.source R n = R (U.sourcePosition R n) :=
  AdaptiveRouter.source_apply U.hit U.hit_computableIn R n

theorem sourcePosition_strictMono (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    StrictMono (U.sourcePosition R) := by
  intro m n hmn
  have h := AdaptiveRouter.counter_mono U.hit (U.source R) hmn.le
  dsimp [sourcePosition]
  omega

theorem source_reduces (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    Reduces (U.source R) (join A R) :=
  (AdaptiveRouter.scan U.hit U.hit_computableIn).output_reduces R

theorem source_computablyRandom (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : KolmogorovLovelandRandomRelative A R) :
    ComputablyRandomRelative A (U.source R) :=
  (AdaptiveRouter.scan U.hit U.hit_computableIn).computablyRandom_output hR

/-- If the counter stabilizes, the source and input have the same tail. -/
theorem source_tail_eq_of_counter_stable (U : UniversalMartinLofTestRelative A)
    (R : Cantor) {c N : ℕ}
    (hc : ∀ n ≥ N, AdaptiveRouter.counter U.hit (U.source R) n = c) :
    ∀ k, U.source R (N + k) = R (N + c + k) := by
  intro k
  rw [U.source_apply]
  unfold sourcePosition
  rw [hc (N + k) (by omega)]
  congr 1
  omega

/-- A non-ML-random input cannot produce an ML-random source. -/
theorem source_not_martinLofRandom (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : ¬MartinLofRandomRelative A (U.source R) := by
  classical
  intro hS
  obtain ⟨j, hj⟩ : ∃ j, U.source R ∉ U.test.level j := by
    simpa only [MartinLofTestRelative.Fails, not_forall] using hS U.test
  have hmiss : ∀ n, U.hit j (ScanRule.inputPrefix (U.source R) n) = false := by
    intro n
    apply Bool.eq_false_iff.mpr
    exact fun h => hj (U.hit_sound (U.source R) j n h)
  have hb := AdaptiveRouter.counter_le_of_miss U.hit (U.source R) j hmiss
  obtain ⟨c, N, hc⟩ := converges_of_monotone_of_bounded
    (AdaptiveRouter.counter_mono U.hit (U.source R)) hb
  apply hR
  exact (martinLofRandomRelative_iff_of_tail_eq
    ⟨N, N + c, U.source_tail_eq_of_counter_stable R hc⟩).mp hS

/-- Every level is eventually passed along a nonrandom source. -/
theorem source_counter_unbounded (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    ∀ j, ∃ n, j ≤ AdaptiveRouter.counter U.hit (U.source R) n := by
  apply AdaptiveRouter.counter_unbounded
  intro j
  exact U.hit_eventually (U.source R) j
    ((U.universal (U.source R)).mp (U.source_not_martinLofRandom hR) j)

/-- A designated filler is the coordinate immediately after a source answer
whose check advanced the level. Its value is never used in choosing the source. -/
def fillerPositions (U : UniversalMartinLofTestRelative A) (R : Cantor) : Set ℕ :=
  {p | ∃ n,
    U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
      (ScanRule.inputPrefix (U.source R) (n + 1)) = true ∧
    p = U.sourcePosition R n + 1}

/-- A designated filler position is never queried by the source scan. -/
theorem filler_ne_sourcePosition (U : UniversalMartinLofTestRelative A) (R : Cantor)
    {p : ℕ} (hp : p ∈ U.fillerPositions R) (m : ℕ) : p ≠ U.sourcePosition R m := by
  obtain ⟨n, hh, rfl⟩ := hp
  by_cases hmn : m ≤ n
  · have h := (U.sourcePosition_strictMono R).monotone hmn
    omega
  · have h := (U.sourcePosition_strictMono R).monotone (by omega : n + 1 ≤ m)
    have he : U.sourcePosition R (n + 1) = U.sourcePosition R n + 2 := by
      unfold sourcePosition
      rw [AdaptiveRouter.counter_succ, hh]
      simp only [bit, ↓reduceIte]
      omega
    omega

/-- Nonrandom inputs designate infinitely many distinct unread filler positions. -/
theorem infinite_fillerPositions (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : (U.fillerPositions R).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hh⟩ := AdaptiveRouter.infinitely_many_hits U.hit (U.source R)
    (U.source_counter_unbounded hR) N
  refine ⟨U.sourcePosition R n + 1, ⟨n, hh, rfl⟩, ?_⟩
  dsimp [sourcePosition]
  omega

/-- The source-side conclusions of the adaptive splitting lemma, including the
infinitude and safety of the still-unread filler coordinates. -/
theorem source_properties (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hKL : KolmogorovLovelandRandomRelative A R) (hML : ¬MartinLofRandomRelative A R) :
    ComputablyRandomRelative A (U.source R) ∧
    ¬MartinLofRandomRelative A (U.source R) ∧
    Reduces (U.source R) (join A R) ∧
    (U.fillerPositions R).Infinite ∧
    (∀ p ∈ U.fillerPositions R, ∀ n, p ≠ U.sourcePosition R n) :=
  ⟨U.source_computablyRandom hKL, U.source_not_martinLofRandom hML,
    U.source_reduces R, U.infinite_fillerPositions hML,
    fun _ hp n => U.filler_ne_sourcePosition R hp n⟩

end Klr.UniversalMartinLofTestRelative
