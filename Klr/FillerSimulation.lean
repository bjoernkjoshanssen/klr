module

public import Klr.FillerSchedulerComputable
public import Klr.Computability.SourceApproximation

/-!
# Progress of the filler simulation on its intended input

The scheduler's caches contain actual source and filler prefixes. A bounded
filler cache would force the source cache to grow without bound, eventually
making the next wager ready. Thus every finite filler prefix is reached.
-/

@[expose] public section

namespace Klr.FillerSimulation

open _root_.Klr.Computability
open AdaptiveFillerCoordinates AdaptiveRouter

variable {A : Oracle} (U : UniversalMartinLofTestRelative A) {R : Cantor}
  (hR : ¬MartinLofRandomRelative A R) {w : List Bool → ℚ}
  (P : SourceApproximation A (U.source R) w)

/-- The actual scheduler state, using a finite-source approximation to the wager. -/
def run (R : Cantor) {w : List Bool → ℚ}
    (P : SourceApproximation A (U.source R) w) (n : ℕ) : FillerScheduler.State :=
  FillerScheduler.run U.hit P.approx U.hit_computableIn P.computable_approx R n

@[simp] theorem run_zero : run U R P 0 = FillerScheduler.initial := rfl

theorem run_succ (n : ℕ) :
    run U R P (n + 1) = FillerScheduler.advance U.hit P.approx (run U R P n)
      (R (FillerScheduler.query U.hit P.approx (run U R P n))) :=
  FillerScheduler.run_succ U.hit P.approx U.hit_computableIn P.computable_approx R n

theorem source_coordinate {u : List Bool}
    (hu : u = ScanRule.inputPrefix (U.source R) u.length) :
    AdaptiveSource.cursor (mark U.hit) u = U.sourcePosition R u.length := by
  rw [cursor_mark_eq]
  change u.length + level U.hit u =
    u.length + level U.hit (ScanRule.inputPrefix (U.source R) u.length)
  exact congrArg (fun v => u.length + level U.hit v) hu

theorem filler_coordinate {u : List Bool} {k p : ℕ}
    (hu : u = ScanRule.inputPrefix (U.source R) u.length)
    (hp : (coords U.hit u)[k]? = some p) : p = U.fillerPosition hR k := by
  have hk := (List.getElem?_eq_some_iff.mp hp).1
  have hc : (coords U.hit u)[k]? = some (U.fillerPosition hR k) := by
    conv_lhs => rw [hu]
    exact getElem?_coords_sourcePrefix U hR u.length k (by simpa only [← hu] using hk)
  exact Option.some.inj (hp.symm.trans hc)

/-- Both caches are the intended prefixes, although physical queries may be reordered. -/
theorem run_correct (n : ℕ) :
    (run U R P n).1 = ScanRule.inputPrefix (U.source R) (run U R P n).1.length ∧
    (run U R P n).2 = ScanRule.inputPrefix (U.filler hR) (run U R P n).2.length := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let s := run U R P n
    have hu : s.1 = ScanRule.inputPrefix (U.source R) s.1.length := ih.1
    have hv : s.2 = ScanRule.inputPrefix (U.filler hR) s.2.length := ih.2
    have he : run U R P (n + 1) = FillerScheduler.advance U.hit P.approx s
        (R (FillerScheduler.query U.hit P.approx s)) := run_succ U P n
    rw [he]
    cases hp : FillerScheduler.plan U.hit P.approx s with
    | none =>
      simp only [FillerScheduler.advance, FillerScheduler.query, hp,
        List.length_append, List.length_singleton]
      have hb : R (AdaptiveSource.cursor (mark U.hit) s.1) = U.source R s.1.length := by
        rw [source_coordinate U hu]
        exact (U.source_apply R s.1.length).symm
      constructor
      · rw [hb, inputPrefix_succ, ← hu]
      · exact hv
    | some a =>
      have hp' := ((FillerScheduler.plan_spec U.hit P.approx s a.1 a.2).mp hp).1
      have hc := filler_coordinate U hR hu hp'
      simp only [FillerScheduler.advance, FillerScheduler.query, hp,
        List.length_append, List.length_singleton]
      constructor
      · exact hu
      · rw [hc]
        change s.2 ++ [U.filler hR s.2.length] = _
        rw [inputPrefix_succ, ← hv]

theorem run_lengths (n : ℕ) :
    (run U R P n).1.length + (run U R P n).2.length = n := by
  unfold run FillerScheduler.run
  rw [FillerScheduler.lengths_state, ScanRuleIn.length_transcript]

theorem filler_count_step (n : ℕ) :
    (run U R P n).2.length ≤ (run U R P (n + 1)).2.length ∧
    (run U R P (n + 1)).2.length ≤ (run U R P n).2.length + 1 := by
  rw [run_succ]
  cases hp : FillerScheduler.plan U.hit P.approx (run U R P n) <;>
    simp only [FillerScheduler.advance, hp, List.length_append, List.length_singleton] <;> omega

theorem filler_count_mono : Monotone (fun n => (run U R P n).2.length) :=
  monotone_nat_of_le_succ (fun n => (filler_count_step U P n).1)

end Klr.FillerSimulation
