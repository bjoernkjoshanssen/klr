module

public import Klr.AdaptiveTestRouter

/-!
# The filler sequence and its Turing bound

The kth filler is the physical coordinate omitted when the source counter
advances from k to k+1. Unboundedness of the counter makes this time exist;
monotonicity makes it unique. These coordinates increase strictly and enumerate
all designated fillers. Their bits are computable from the routing oracle
joined with the input, using the actual relative search machinery.

No randomness property of the filler sequence is asserted here.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace AdaptiveRouter

/-- An unbounded counter with zero/one increments crosses every level. -/
theorem exists_hit_at_level (hit : ℕ → List Bool → Bool) (S : Cantor)
    (hu : ∀ j, ∃ n, j ≤ counter hit S n) (k : ℕ) :
    ∃ n, counter hit S n = k ∧ hit (counter hit S n)
      (ScanRule.inputPrefix S (n + 1)) = true := by
  have hex : ∃ n, k < counter hit S n := by
    obtain ⟨n, hn⟩ := hu (k + 1)
    exact ⟨n, by omega⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro hz
    have h := Nat.find_spec hex
    rw [hz, counter_zero] at h
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hnext : k < counter hit S (n + 1) := by simpa [hn] using Nat.find_spec hex
  have hprev : counter hit S n ≤ k :=
    Nat.le_of_not_gt (Nat.find_min hex (by omega))
  have hs := counter_succ hit S n
  cases hh : hit (counter hit S n) (ScanRule.inputPrefix S (n + 1)) with
  | false =>
    simp only [hh, bit_false, Nat.add_zero] at hs
    omega
  | true =>
    simp only [hh, bit_true] at hs
    exact ⟨n, by omega, hh⟩

/-- A counter level can have only one advancing source time. -/
theorem hit_time_unique (hit : ℕ → List Bool → Bool) (S : Cantor)
    {k m n : ℕ} (hm : counter hit S m = k)
    (hmhit : hit (counter hit S m) (ScanRule.inputPrefix S (m + 1)) = true)
    (hn : counter hit S n = k)
    (hnhit : hit (counter hit S n) (ScanRule.inputPrefix S (n + 1)) = true) : m = n := by
  have hm' : counter hit S (m + 1) = k + 1 := by
    rw [counter_succ, hmhit, bit_true, hm]
  have hn' : counter hit S (n + 1) = k + 1 := by
    rw [counter_succ, hnhit, bit_true, hn]
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have h := counter_mono hit S (show m + 1 ≤ n by omega)
    omega
  · exact heq
  · have h := counter_mono hit S (show n + 1 ≤ m by omega)
    omega

end AdaptiveRouter

namespace UniversalMartinLofTestRelative

variable {A : Oracle}

theorem exists_fillerTime (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) :
    ∃ n, AdaptiveRouter.counter U.hit (U.source R) n = k ∧
      U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
        (ScanRule.inputPrefix (U.source R) (n + 1)) = true :=
  AdaptiveRouter.exists_hit_at_level U.hit (U.source R) (U.source_counter_unbounded hR) k

/-- Source time at which the kth filler is designated. -/
def fillerTime (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) : ℕ :=
  Nat.find (U.exists_fillerTime hR k)

theorem fillerTime_spec (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) :
    AdaptiveRouter.counter U.hit (U.source R) (U.fillerTime hR k) = k ∧
      U.hit (AdaptiveRouter.counter U.hit (U.source R) (U.fillerTime hR k))
        (ScanRule.inputPrefix (U.source R) (U.fillerTime hR k + 1)) = true :=
  Nat.find_spec (U.exists_fillerTime hR k)

theorem fillerTime_eq_of_hit (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) {k n : ℕ}
    (hk : AdaptiveRouter.counter U.hit (U.source R) n = k)
    (hh : U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
      (ScanRule.inputPrefix (U.source R) (n + 1)) = true) : U.fillerTime hR k = n :=
  AdaptiveRouter.hit_time_unique U.hit (U.source R)
    (U.fillerTime_spec hR k).1 (U.fillerTime_spec hR k).2 hk hh

theorem fillerTime_strictMono (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : StrictMono (U.fillerTime hR) := by
  intro j k hjk
  by_contra hnot
  have hm := AdaptiveRouter.counter_mono U.hit (U.source R) (Nat.le_of_not_gt hnot)
  rw [(U.fillerTime_spec hR k).1, (U.fillerTime_spec hR j).1] at hm
  omega

/-- The kth omitted coordinate, listed in physical increasing order. -/
def fillerPosition (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) : ℕ :=
  U.sourcePosition R (U.fillerTime hR k) + 1

theorem fillerPosition_eq (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) :
    U.fillerPosition hR k = U.fillerTime hR k + k + 1 := by
  rw [fillerPosition, sourcePosition, (U.fillerTime_spec hR k).1]

theorem fillerPosition_strictMono (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : StrictMono (U.fillerPosition hR) := by
  intro j k hjk
  have h := U.sourcePosition_strictMono R (U.fillerTime_strictMono hR hjk)
  dsimp only [fillerPosition]
  omega

theorem fillerPosition_mem (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) (k : ℕ) :
    U.fillerPosition hR k ∈ U.fillerPositions R :=
  ⟨U.fillerTime hR k, (U.fillerTime_spec hR k).2, rfl⟩

/-- The enumeration includes every designated filler and no additional position. -/
theorem range_fillerPosition (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    Set.range (U.fillerPosition hR) = U.fillerPositions R := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    exact U.fillerPosition_mem hR k
  · rintro ⟨n, hh, rfl⟩
    refine ⟨AdaptiveRouter.counter U.hit (U.source R) n, ?_⟩
    rw [fillerPosition, U.fillerTime_eq_of_hit hR rfl hh]

theorem fillerPosition_ne_sourcePosition (U : UniversalMartinLofTestRelative A)
    {R : Cantor} (hR : ¬MartinLofRandomRelative A R) (k n : ℕ) :
    U.fillerPosition hR k ≠ U.sourcePosition R n :=
  U.filler_ne_sourcePosition R (U.fillerPosition_mem hR k) n

/-- Finite source prefixes can be computed from the oracle joined with the source. -/
theorem sourcePrefix_computableIn (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    ComputableIn {oracleFunction (join A (U.source R))} (ScanRule.inputPrefix (U.source R)) := by
  have hS := RelativeComputable.join_right (computableIn_oracle (U.source R)) A
  have hb : ComputableIn₂ {oracleFunction (join A (U.source R))}
      (fun (_ : Unit) (n : ℕ) => U.source R n) :=
    RelativeComputable.comp (f := U.source R) (g := fun p : Unit × ℕ => p.2)
      hS ComputableIn.snd
  exact RelativeComputable.comp
    (f := fun p : Unit × ℕ => (List.range p.2).map (U.source R))
    (g := fun n : ℕ => ((), n)) (RelativeComputable.tabulate hb)
    ((Primrec.const ()).pair Primrec.id).computableIn

theorem sourceCounter_computableIn (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    ComputableIn {oracleFunction (join A (U.source R))}
      (AdaptiveRouter.counter U.hit (U.source R)) :=
  RelativeComputable.comp (f := AdaptiveRouter.level U.hit)
    (g := ScanRule.inputPrefix (U.source R))
    (RelativeComputable.join_left (AdaptiveRouter.level_computableIn U.hit U.hit_computableIn)
      (U.source R))
    (U.sourcePrefix_computableIn R)

theorem sourcePosition_computableIn (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    ComputableIn {oracleFunction (join A (U.source R))} (U.sourcePosition R) :=
  RelativeComputable.comp₂ (f := Nat.add) (g := fun n : ℕ => n)
    (h := AdaptiveRouter.counter U.hit (U.source R)) Primrec.nat_add.computableIn₂
    ComputableIn.id (U.sourceCounter_computableIn R)

private def fillerCheck (U : UniversalMartinLofTestRelative A) (R : Cantor)
    (k n : ℕ) : Bool :=
  decide (AdaptiveRouter.counter U.hit (U.source R) n = k) &&
    U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
      (ScanRule.inputPrefix (U.source R) (n + 1))

private theorem fillerCheck_eq_true (U : UniversalMartinLofTestRelative A) (R : Cantor)
    (k n : ℕ) : fillerCheck U R k n = true ↔
      AdaptiveRouter.counter U.hit (U.source R) n = k ∧
      U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
        (ScanRule.inputPrefix (U.source R) (n + 1)) = true := by
  simp only [fillerCheck, Bool.and_eq_true, decide_eq_true_eq]

private theorem fillerCheck_computableIn (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    ComputableIn₂ {oracleFunction (join A (U.source R))} (fillerCheck U R) := by
  have hc : ComputableIn {oracleFunction (join A (U.source R))} (fun p : ℕ × ℕ =>
      AdaptiveRouter.counter U.hit (U.source R) p.2) :=
    RelativeComputable.comp (f := AdaptiveRouter.counter U.hit (U.source R))
      (g := fun p : ℕ × ℕ => p.2) (U.sourceCounter_computableIn R) ComputableIn.snd
  have he : ComputableIn {oracleFunction (join A (U.source R))} (fun p : ℕ × ℕ =>
      decide (AdaptiveRouter.counter U.hit (U.source R) p.2 = p.1)) :=
    RelativeComputable.comp₂ (f := fun m n : ℕ => decide (m = n))
      (g := fun p : ℕ × ℕ => AdaptiveRouter.counter U.hit (U.source R) p.2)
      (h := fun p : ℕ × ℕ => p.1) Primrec.eq.decide.computableIn₂ hc ComputableIn.fst
  have hp : ComputableIn {oracleFunction (join A (U.source R))} (fun p : ℕ × ℕ =>
      ScanRule.inputPrefix (U.source R) (p.2 + 1)) :=
    RelativeComputable.comp (f := ScanRule.inputPrefix (U.source R))
      (g := fun p : ℕ × ℕ => p.2 + 1) (U.sourcePrefix_computableIn R)
      (Primrec.succ.comp Primrec.snd).computableIn
  have hh : ComputableIn {oracleFunction (join A (U.source R))} (fun p : ℕ × ℕ =>
      U.hit (AdaptiveRouter.counter U.hit (U.source R) p.2)
        (ScanRule.inputPrefix (U.source R) (p.2 + 1))) :=
    RelativeComputable.comp₂ (f := U.hit)
      (g := fun p : ℕ × ℕ => AdaptiveRouter.counter U.hit (U.source R) p.2)
      (h := fun p : ℕ × ℕ => ScanRule.inputPrefix (U.source R) (p.2 + 1))
      (RelativeComputable.join_left U.hit_computableIn (U.source R)) hc hp
  exact RelativeComputable.comp₂ (f := Bool.and)
    (g := fun p : ℕ × ℕ => decide (AdaptiveRouter.counter U.hit (U.source R) p.2 = p.1))
    (h := fun p : ℕ × ℕ => U.hit (AdaptiveRouter.counter U.hit (U.source R) p.2)
      (ScanRule.inputPrefix (U.source R) (p.2 + 1))) Primrec.and.computableIn₂ he hh

/-- Searching for the unique time of each advance uses no additional jump. -/
theorem fillerTime_computableIn (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    ComputableIn {oracleFunction (join A (U.source R))} (U.fillerTime hR) := by
  let E (k n : ℕ) : Option ℕ := cond (fillerCheck U R k n) (some n) none
  have ho : Primrec₂ (fun (b : Bool) (n : ℕ) => cond b (some n) none) :=
    Primrec.cond Primrec.fst (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hE : ComputableIn₂ {oracleFunction (join A (U.source R))} E :=
    RelativeComputable.comp₂ (f := fun (b : Bool) (n : ℕ) => cond b (some n) none)
      (g := fun p : ℕ × ℕ => fillerCheck U R p.1 p.2)
      (h := fun p : ℕ × ℕ => p.2) ho.computableIn₂
      (fillerCheck_computableIn U R) ComputableIn.snd
  have ht := RelativeComputable.encode_recursive
    (RelativeComputable.comp (f := fun p : ℕ × ℕ => E p.1 p.2)
      (g := Nat.unpair) hE Primrec.unpair.computableIn)
  apply RecursiveIn.iff_nat.mpr
  apply total_search ht (U.fillerTime hR)
  · intro k n value hv
    cases hh : fillerCheck U R k n with
    | false => simp [E, hh] at hv
    | true =>
      have he : value = n := by simpa [E, hh] using hv.symm
      obtain ⟨hk, hhit⟩ := (fillerCheck_eq_true U R k n).mp hh
      exact he.trans (U.fillerTime_eq_of_hit hR hk hhit).symm
  · intro k
    refine ⟨U.fillerTime hR k, U.fillerTime hR k, ?_⟩
    have hh := (fillerCheck_eq_true U R k (U.fillerTime hR k)).mpr (U.fillerTime_spec hR k)
    simp [E, hh]

theorem fillerPosition_computableIn (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    ComputableIn {oracleFunction (join A (U.source R))} (U.fillerPosition hR) :=
  RelativeComputable.comp (f := Nat.succ)
    (g := fun k => U.sourcePosition R (U.fillerTime hR k)) Primrec.succ.computableIn
    (RelativeComputable.comp (f := U.sourcePosition R) (g := U.fillerTime hR)
      (U.sourcePosition_computableIn R) (U.fillerTime_computableIn hR))

/-- The source join uses no information beyond the original oracle and input. -/
theorem sourceJoin_reduces (U : UniversalMartinLofTestRelative A) (R : Cantor) :
    Reduces (join A (U.source R)) (join A R) :=
  join_reduces (reduces_join_left A R) (U.source_reduces R)

/-- The designation times can also be computed directly from the original input. -/
theorem fillerTime_computableIn_input (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    ComputableIn {oracleFunction (join A R)} (U.fillerTime hR) :=
  RelativeComputable.transfer (U.fillerTime_computableIn hR) (U.sourceJoin_reduces R)

/-- The physical filler coordinates can be computed from the original input. -/
theorem fillerPosition_computableIn_input (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) :
    ComputableIn {oracleFunction (join A R)} (U.fillerPosition hR) :=
  RelativeComputable.transfer (U.fillerPosition_computableIn hR) (U.sourceJoin_reduces R)

/-- Filler answers in increasing order of their physical input coordinates. -/
def filler (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : Cantor :=
  fun k => R (U.fillerPosition hR k)

/-- The filler sequence is computable from the routing oracle joined with the input. -/
theorem filler_reduces (U : UniversalMartinLofTestRelative A) {R : Cantor}
    (hR : ¬MartinLofRandomRelative A R) : Reduces (U.filler hR) (join A R) := by
  apply (reduces_iff_computableIn _ _).mpr
  exact RelativeComputable.comp (f := R) (g := U.fillerPosition hR)
    (RelativeComputable.join_right (computableIn_oracle R) A)
    (U.fillerPosition_computableIn_input hR)

end UniversalMartinLofTestRelative

end Klr
