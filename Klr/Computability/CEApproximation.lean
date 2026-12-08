module

public import Klr.Computability.CEStages
public import Klr.Computability.OracleEnumeration
public import Klr.Computability.RelativeWitness
public import Klr.Computability.FiniteFirst
public import Klr.Computability.Join

/-!
# Effective convergence moduli for computations in a c.e. oracle

If `C` is enumerable in `A`, computes `A`, and computes a total numerical
function, then that function has an `A`-computable optional approximation with
a convergence modulus computable in `C`. The approximation retains shorter
oracle tables and selects the first successful bounded trial. Once one true
finite table has stabilized, all earlier trials are sound, so a later
incorrect table cannot displace that successful trial.
-/

@[expose] public section

namespace Klr.Computability.CEApproximation

open Encodable OracleSimulation

/-- One ordinary bounded evaluation on a supplied finite table. -/
def evaluate (d : Nat.Partrec.Code) (n s : ℕ) (L : List ℕ) : Option ℕ :=
  d.evaln s (Nat.pair (encode L) n)

theorem evaluate_primrec (d : Nat.Partrec.Code) :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => evaluate d p.1.1 p.1.2 p.2) :=
  Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair (Primrec.const d)).pair
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)))

variable (r : ℕ → ℕ → Bool) (d : Nat.Partrec.Code)

/-- Evaluate on one retained prefix of the current c.e. oracle approximation. -/
def trial (n s j : ℕ) : Option ℕ := evaluate d n s (CEStages.table r s j)

theorem trial_computableIn {A : Oracle} (hr : ComputableIn₂ {oracleFunction A} r) :
    ComputableIn {oracleFunction A}
      (fun p : (ℕ × ℕ) × ℕ => trial r d p.1.1 p.1.2 p.2) := by
  have ht : ComputableIn {oracleFunction A}
      (fun p : (ℕ × ℕ) × ℕ => CEStages.table r p.1.2 p.2) :=
    RelativeComputable.comp₂ (f := CEStages.table r)
      (g := fun p : (ℕ × ℕ) × ℕ => p.1.2) (h := fun p : (ℕ × ℕ) × ℕ => p.2)
      (CEStages.table_computableIn r hr)
      (Primrec.snd.comp Primrec.fst).computableIn ComputableIn.snd
  exact RelativeComputable.comp
    (f := fun p : (ℕ × ℕ) × List ℕ => evaluate d p.1.1 p.1.2 p.2)
    (g := fun p : (ℕ × ℕ) × ℕ => (p.1, CEStages.table r p.1.2 p.2))
    (evaluate_primrec d).computableIn (RelativeComputable.pair ComputableIn.fst ht)

/-- The approximation searches prefix lengths in increasing order. -/
def approx (n s : ℕ) : Option ℕ :=
  FiniteFirst.first ((List.range (s + 1)).map (trial r d n s))

theorem approx_computableIn {A : Oracle} (hr : ComputableIn₂ {oracleFunction A} r) :
    ComputableIn₂ {oracleFunction A} (approx r d) := by
  have ht := RelativeComputable.tabulate (f := fun p : ℕ × ℕ => trial r d p.1 p.2)
    (trial_computableIn r d hr)
  have hl : ComputableIn {oracleFunction A} (fun p : ℕ × ℕ =>
      (List.range (p.2 + 1)).map (trial r d p.1 p.2)) :=
    RelativeComputable.comp
      (f := fun p : (ℕ × ℕ) × ℕ => (List.range p.2).map (trial r d p.1.1 p.1.2))
      (g := fun p : ℕ × ℕ => (p, p.2 + 1)) ht
      (Primrec.id.pair (Primrec.succ.comp Primrec.snd)).computableIn
  exact RelativeComputable.comp (f := FiniteFirst.first)
    (g := fun p : ℕ × ℕ => (List.range (p.2 + 1)).map (trial r d p.1 p.2))
    FiniteFirst.first_primrec.computableIn hl

/-- The corresponding trial using the true finite oracle table. -/
def trueTrial (C : Oracle) (n s j : ℕ) : Option ℕ :=
  evaluate d n s (CEStages.trueTable C j)

theorem trueTrial_computableIn {A C : Oracle}
    (hC : ComputableIn {oracleFunction A} C) :
    ComputableIn {oracleFunction A}
      (fun p : (ℕ × ℕ) × ℕ => trueTrial d C p.1.1 p.1.2 p.2) := by
  have ht : ComputableIn {oracleFunction A}
      (fun p : (ℕ × ℕ) × ℕ => CEStages.trueTable C p.2) :=
    RelativeComputable.comp (f := CEStages.trueTable C) (g := fun p : (ℕ × ℕ) × ℕ => p.2)
      (CEStages.trueTable_computableIn hC) ComputableIn.snd
  exact RelativeComputable.comp
    (f := fun p : (ℕ × ℕ) × List ℕ => evaluate d p.1.1 p.1.2 p.2)
    (g := fun p : (ℕ × ℕ) × ℕ => (p.1, CEStages.trueTable C p.2))
    (evaluate_primrec d).computableIn (RelativeComputable.pair ComputableIn.fst ht)

/-- A finite certificate of permanent correctness: an agreeing prefix and a
successful true trial at that prefix. -/
def ready (C : Oracle) (n s : ℕ) : Bool :=
  (List.range (s + 1)).any fun j =>
    CEStages.agrees r C s j && (trueTrial d C n s j).isSome

theorem ready_iff (C : Oracle) (n s : ℕ) :
    ready r d C n s = true ↔ ∃ j, j ≤ s ∧ CEStages.agrees r C s j = true ∧
      (trueTrial d C n s j).isSome = true := by
  simp only [ready, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true]

theorem ready_computableIn {A C : Oracle}
    (hr : ComputableIn₂ {oracleFunction A} r) (hC : ComputableIn {oracleFunction A} C) :
    ComputableIn₂ {oracleFunction A} (ready r d C) := by
  have ha : ComputableIn {oracleFunction A} (fun p : (ℕ × ℕ) × ℕ =>
      CEStages.agrees r C p.1.2 p.2) :=
    RelativeComputable.comp₂ (f := CEStages.agrees r C)
      (g := fun p : (ℕ × ℕ) × ℕ => p.1.2) (h := fun p : (ℕ × ℕ) × ℕ => p.2)
      (CEStages.agrees_computableIn r hr hC)
      (Primrec.snd.comp Primrec.fst).computableIn ComputableIn.snd
  have ht : ComputableIn {oracleFunction A} (fun p : (ℕ × ℕ) × ℕ =>
      (trueTrial d C p.1.1 p.1.2 p.2).isSome) :=
    RelativeComputable.comp (f := Option.isSome)
      (g := fun p : (ℕ × ℕ) × ℕ => trueTrial d C p.1.1 p.1.2 p.2)
      Primrec.option_isSome.computableIn (trueTrial_computableIn d hC)
  have hb : ComputableIn₂ {oracleFunction A} (fun p : ℕ × ℕ => fun j =>
      CEStages.agrees r C p.2 j && (trueTrial d C p.1 p.2 j).isSome) :=
    RelativeComputable.comp₂ (f := Bool.and)
      (g := fun p : (ℕ × ℕ) × ℕ => CEStages.agrees r C p.1.2 p.2)
      (h := fun p : (ℕ × ℕ) × ℕ => (trueTrial d C p.1.1 p.1.2 p.2).isSome)
      Primrec.and.computableIn₂ ha ht
  exact RelativeComputable.comp
    (f := fun p : (ℕ × ℕ) × ℕ => (List.range p.2).any fun j =>
      CEStages.agrees r C p.1.2 j && (trueTrial d C p.1.1 p.1.2 j).isSome)
    (g := fun p : ℕ × ℕ => (p, p.2 + 1)) (RelativeComputable.any_lt hb)
    (Primrec.id.pair (Primrec.succ.comp Primrec.snd)).computableIn

/-- The actual finite-table approximation property of the compiled total function. -/
def Realizes (C : Oracle) (f : ℕ → ℕ) (d : Nat.Partrec.Code) : Prop :=
  ∀ n, Approximates (Part.some (f n)) (fun j =>
    d.eval (Nat.pair (encode (CEStages.trueTable C j)) n))

variable {C : Oracle} {f : ℕ → ℕ}

theorem trueTrial_sound (hd : Realizes C f d) {n s j v : ℕ}
    (hv : trueTrial d C n s j = some v) : v = f n :=
  Part.mem_some_iff.mp ((hd n).1 j v
    (Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hv)))

theorem trueTrial_mono {n s t j v : ℕ} (hst : s ≤ t)
    (hv : trueTrial d C n s j = some v) : trueTrial d C n t j = some v :=
  Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hst (Option.mem_def.mpr hv))

variable (hspec : ∀ n, C n = true ↔ ∃ s, r n s = true)

include hspec in
theorem exists_ready (hd : Realizes C f d) (n : ℕ) :
    ∃ s, ready r d C n s = true := by
  obtain ⟨j, hj⟩ := (hd n).2 (f n) (Part.mem_some _)
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp (hj j le_rfl)
  obtain ⟨u, hu⟩ := CEStages.exists_agrees r hspec j
  let s := max j (max t u)
  have hjs : j ≤ s := Nat.le_max_left _ _
  have hts : t ≤ s := (Nat.le_max_left t u).trans (Nat.le_max_right _ _)
  have hus : u ≤ s := (Nat.le_max_right t u).trans (Nat.le_max_right _ _)
  refine ⟨s, (ready_iff r d C n s).mpr ⟨j, hjs, CEStages.agrees_mono r hspec hus hu, ?_⟩⟩
  apply Option.isSome_iff_exists.mpr
  exact ⟨f n, Nat.Partrec.Code.evaln_mono hts ht⟩

include hspec in
/-- An accepted finite certificate makes every later approximation correct. -/
theorem ready_stabilizes (hd : Realizes C f d) {n s t : ℕ}
    (hs : ready r d C n s = true) (hst : s ≤ t) :
    approx r d n t = some (f n) := by
  obtain ⟨j, hjs, hagree, htrial⟩ := (ready_iff r d C n s).mp hs
  have hat : CEStages.agrees r C t j = true := CEStages.agrees_mono r hspec hst hagree
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp htrial
  have hv' : trueTrial d C n s j = some v := hv
  have he := trueTrial_sound d hd hv'
  subst v
  have hgood : trial r d n t j = some (f n) := by
    rw [trial, CEStages.table_eq_of_agrees r le_rfl hat]
    exact trueTrial_mono d hst hv'
  apply FiniteFirst.first_range_eq_some (hjs.trans hst) hgood
  intro k hk w hw
  have ht : trueTrial d C n t k = some w := by
    simpa only [trial, trueTrial, CEStages.table_eq_of_agrees r hk hat] using hw
  exact trueTrial_sound d hd ht

/-- A total function computable in a relatively c.e. upper oracle has a base
oracle approximation with an upper-oracle-computable eventual modulus. -/
theorem exists_approximation {A C : Oracle} {f : ℕ → ℕ}
    (hAC : Reduces A C) (hCE : REPredRelative A (fun n => C n = true))
    (hf : ComputableIn {oracleFunction C} f) :
    ∃ (a : ℕ → ℕ → Option ℕ) (m : ℕ → ℕ),
      ComputableIn₂ {oracleFunction A} a ∧ ComputableIn {oracleFunction C} m ∧
      ∀ n s, m n ≤ s → a n s = some (f n) := by
  obtain ⟨r, hr, hspec⟩ := hCE
  obtain ⟨d, hd⟩ := OracleEnumeration.exists_finite_code (RecursiveIn.iff_nat.mp hf)
  have hd' : Realizes C f d := hd
  have hready : ComputableIn₂ {oracleFunction C} (ready r d C) :=
    ready_computableIn r d (RelativeComputable.transfer hr hAC) (computableIn_oracle C)
  obtain ⟨m, hm, hmspec⟩ := RelativeSearch.exists_computableIn_witness hready
    (exists_ready r d hspec hd')
  exact ⟨approx r d, m, approx_computableIn r d hr, hm,
    fun n s hns => ready_stabilizes r d hspec hd' (hmspec n) hns⟩

end Klr.Computability.CEApproximation
