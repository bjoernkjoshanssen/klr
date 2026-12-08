module

public import Klr.FillerSimulation

/-!
# Every virtual filler wager is eventually performed

If the number of completed filler wagers stayed bounded, monotonicity would
make the filler cache stabilize. Every subsequent physical query would enlarge
the source cache. Eventually both the next reserved filler coordinate and its
rational wager would be available, forcing another filler query. The resulting
unbounded count increases by at most one, so it reaches every natural number.
-/

@[expose] public section

namespace Klr.FillerSimulation

open _root_.Klr.Computability
open AdaptiveFillerCoordinates AdaptiveRouter

variable {A : Oracle} (U : UniversalMartinLofTestRelative A) {R : Cantor}
  (hR : ¬MartinLofRandomRelative A R) {w : List Bool → ℚ}
  (P : SourceApproximation A (U.source R) w)

include hR

/-- A bounded filler count would eventually have both its next target and next
wager available, contradicting stabilization of that count. -/
theorem filler_count_unbounded :
    ∀ k, ∃ n, k ≤ (run U R P n).2.length := by
  classical
  intro k
  by_contra h
  have hb : ∀ n, (run U R P n).2.length ≤ k := by
    intro n
    have hn : ¬k ≤ (run U R P n).2.length := fun hn => h ⟨n, hn⟩
    omega
  obtain ⟨c, N, hc⟩ := converges_of_monotone_of_bounded (filler_count_mono U P) hb
  obtain ⟨M, hM⟩ := P.eventually_at_length (ScanRule.inputPrefix (U.filler hR) c)
  obtain ⟨Q, hQ⟩ := U.source_counter_unbounded hR (c + 1)
  let n := N + c + M + Q
  have hn : N ≤ n := by omega
  have hcn : (run U R P n).2.length = c := hc n hn
  have hl := run_lengths U P n
  have hm : M ≤ (run U R P n).1.length := by omega
  have hq : Q ≤ (run U R P n).1.length := by omega
  have hu := (run_correct U hR P n).1
  have hv : (run U R P n).2 = ScanRule.inputPrefix (U.filler hR) c := by
    simpa only [hcn] using (run_correct U hR P n).2
  have hsource : U.source R ∈ cylinder (run U R P n).1 := by
    rw [hu]
    exact ScanRule.mem_cylinder_inputPrefix _ _
  have happrox : P.approx (run U R P n).1 (run U R P n).2 (run U R P n).1.length =
      some (w (ScanRule.inputPrefix (U.filler hR) c)) := by
    rw [hv]
    exact hM _ hsource hm
  have hcounter : c < counter U.hit (U.source R) (run U R P n).1.length :=
    (Nat.lt_succ_self c).trans_le
      (hQ.trans (counter_mono U.hit (U.source R) hq))
  have hcoords : c < (coords U.hit (run U R P n).1).length := by
    rw [length_coords, hu]
    exact hcounter
  let p := (coords U.hit (run U R P n).1)[c]'hcoords
  have hp : (coords U.hit (run U R P n).1)[(run U R P n).2.length]? = some p := by
    rw [hcn]
    exact List.getElem?_eq_getElem hcoords
  have hplan : FillerScheduler.plan U.hit P.approx (run U R P n) =
      some (p, w (ScanRule.inputPrefix (U.filler hR) c)) :=
    (FillerScheduler.plan_spec U.hit P.approx _ _ _).mpr ⟨hp, happrox⟩
  have hstep : (run U R P (n + 1)).2.length = (run U R P n).2.length + 1 := by
    rw [run_succ U P n]
    simp only [FillerScheduler.advance, hplan, List.length_append, List.length_singleton]
  have hnext := hc (n + 1) (by omega)
  omega

/-- The simulation completes every finite number of filler wagers. -/
theorem reaches_filler_count (k : ℕ) : ∃ n, (run U R P n).2.length = k := by
  classical
  let hex := filler_count_unbounded U hR P k
  let n := Nat.find hex
  have hn : k ≤ (run U R P n).2.length := Nat.find_spec hex
  refine ⟨n, ?_⟩
  by_cases hz : n = 0
  · have hzero : (run U R P n).2.length = 0 := by rw [hz]; rfl
    omega
  · have hprev : (run U R P (n - 1)).2.length < k := by
      apply Nat.lt_of_not_ge
      exact Nat.find_min hex (show n - 1 < Nat.find hex by change n - 1 < n; omega)
    have hstep := (filler_count_step U P (n - 1)).2
    have he : n - 1 + 1 = n := by omega
    rw [he] at hstep
    omega

/-- At some physical time the entire desired virtual transcript is present. -/
theorem reaches_filler_prefix (k : ℕ) :
    ∃ n, (run U R P n).2 = ScanRule.inputPrefix (U.filler hR) k := by
  obtain ⟨n, hn⟩ := reaches_filler_count U hR P k
  exact ⟨n, by simpa only [hn] using (run_correct U hR P n).2⟩

end Klr.FillerSimulation
