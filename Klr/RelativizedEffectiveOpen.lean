module

public import Klr.EffectiveSearch
public import Klr.Computability.Hyperimmune

/-!
# Effective open sets relative to a Boolean oracle

Relative enumerability is witnessed by a total bounded recognizer computable in
the oracle, using Mathlib's `ComputableIn`. Existential projection dovetails the
witness and computation stage. Every such recognizer is compiled to the finite
oracle simulation already used to define the jump; natural-number program codes
therefore suffice to enumerate relative effective open families.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

/-- A predicate enumerable using the oracle, with an actual computable bounded
recognizer. No convergence modulus is required. -/
def REPredRelative (A : Oracle) {α : Type*} [Primcodable α] (W : α → Prop) : Prop :=
  ∃ r : α → ℕ → Bool, ComputableIn₂ {oracleFunction A} r ∧
    ∀ a, W a ↔ ∃ stage, r a stage = true

namespace REPredRelative

variable {A B : Oracle} {α β : Type*} [Primcodable α] [Primcodable β]

theorem of_eq {W V : α → Prop} (hW : REPredRelative A W)
    (h : ∀ a, W a ↔ V a) : REPredRelative A V := by
  obtain ⟨r, hr, hspec⟩ := hW
  exact ⟨r, hr, fun a => (h a).symm.trans (hspec a)⟩

theorem transfer {W : α → Prop} (hW : REPredRelative A W) (hAB : Reduces A B) :
    REPredRelative B W := by
  obtain ⟨r, hr, hspec⟩ := hW
  exact ⟨r, RelativeComputable.transfer hr hAB, hspec⟩

theorem of_computableIn {r : α → Bool} (hr : ComputableIn {oracleFunction A} r) :
    REPredRelative A (fun a => r a = true) := by
  refine ⟨fun a _ => r a, RelativeComputable.comp hr ComputableIn.fst, ?_⟩
  simp

theorem comp {W : β → Prop} {f : α → β} (hW : REPredRelative A W)
    (hf : ComputableIn {oracleFunction A} f) : REPredRelative A (fun a => W (f a)) := by
  obtain ⟨r, hr, hspec⟩ := hW
  refine ⟨fun a stage => r (f a) stage,
    RelativeComputable.comp hr
      (RelativeComputable.pair (RelativeComputable.comp hf ComputableIn.fst)
        ComputableIn.snd), fun a => hspec (f a)⟩

theorem and {W V : α → Prop} (hW : REPredRelative A W)
    (hV : REPredRelative A V) : REPredRelative A (fun a => W a ∧ V a) := by
  obtain ⟨r, hr, hspec⟩ := hW
  obtain ⟨s, hs, hspec'⟩ := hV
  have hi : Primrec (fun p : α × ℕ => (p.1, (Nat.unpair p.2).1)) :=
    Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hj : Primrec (fun p : α × ℕ => (p.1, (Nat.unpair p.2).2)) :=
    Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  refine ⟨fun a stage => r a (Nat.unpair stage).1 && s a (Nat.unpair stage).2,
    RelativeComputable.comp₂ Primrec.and.computableIn₂
      (RelativeComputable.comp hr hi.computableIn)
      (RelativeComputable.comp hs hj.computableIn), ?_⟩
  intro a
  dsimp only
  rw [hspec a, hspec' a]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨Nat.pair i j, by simp [hi, hj]⟩
  · rintro ⟨stage, h⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, hj⟩ := h
    exact ⟨⟨_, hi⟩, ⟨_, hj⟩⟩

/-- Existential projection uses paired witness and stage codes, so a divergent
unsuccessful witness cannot block a later successful one. -/
theorem exists_projection [Inhabited β] {W : α × β → Prop} (hW : REPredRelative A W) :
    REPredRelative A (fun a => ∃ b, W (a, b)) := by
  obtain ⟨r, hr, hspec⟩ := hW
  let input (p : α × ℕ) : (α × β) × ℕ :=
    ((p.1, RelativeComputable.decodeDefault (Nat.unpair p.2).1), (Nat.unpair p.2).2)
  have hi : Primrec input :=
    (Primrec.fst.pair (RelativeComputable.primrec_decodeDefault.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  refine ⟨fun a stage => r (input (a, stage)).1 (input (a, stage)).2,
    RelativeComputable.comp hr hi.computableIn, ?_⟩
  intro a
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨stage, hs⟩ := (hspec (a, b)).mp hb
    exact ⟨Nat.pair (Encodable.encode b) stage, by simpa [input] using hs⟩
  · rintro ⟨stage, hs⟩
    exact ⟨RelativeComputable.decodeDefault (Nat.unpair stage).1,
      (hspec _).mpr ⟨(Nat.unpair stage).2, hs⟩⟩

/-- Ordinary enumeration is valid relative to every oracle. -/
theorem of_rePred {W : α → Prop} (hW : REPred W) : REPredRelative A W := by
  obtain ⟨c, hc⟩ := exists_programAccepts hW
  refine ⟨fun a stage => (c.evaln stage (Encodable.encode a)).isSome, ?_, ?_⟩
  · exact (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).computableIn
  · intro a
    rw [← hc a]
    constructor
    · intro ha
      obtain ⟨value, hv⟩ := Part.dom_iff_mem.mp ha
      obtain ⟨stage, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      exact ⟨stage, Option.isSome_iff_exists.mpr ⟨value, hs⟩⟩
    · rintro ⟨stage, hs⟩
      obtain ⟨value, hv⟩ := Option.isSome_iff_exists.mp hs
      exact (Nat.Partrec.Code.evaln_sound hv).1

/-- A computable oracle contributes no additional enumerable predicates. -/
theorem iff_of_computable (hA : Computable A) {W : α → Prop} :
    REPredRelative A W ↔ REPred W := by
  constructor
  · rintro ⟨r, hr, hspec⟩
    have hc : Computable (fun p : α × ℕ => r p.1 p.2) :=
      (computableIn_iff_of_computable_oracle hA).mp hr
    have hp : ComputablePred (fun p : α × ℕ => r p.1 p.2 = true) :=
      ComputablePred.computable_iff.mpr ⟨_, hc, rfl⟩
    exact (rePred_exists hp.to_re).of_eq (fun a => (hspec a).symm)
  · exact of_rePred

@[simp] theorem zeroOracle_iff {W : α → Prop} : REPredRelative zeroOracle W ↔ REPred W :=
  iff_of_computable computable_zeroOracle

end REPredRelative

/-- Acceptance by one natural-number oracle program, evaluated with finite
oracle prefixes and bounded ordinary computation. -/
def programAcceptsRelative (A : Oracle) (code : ℕ) {α : Type*} [Primcodable α]
    (a : α) : Prop := OracleJump.Halts A code (Encodable.encode a)

theorem programAcceptsRelative_re (A : Oracle) (code : ℕ)
    {α : Type*} [Primcodable α] : REPredRelative A (programAcceptsRelative A code (α := α)) := by
  have hrun : ComputableIn {oracleFunction A} (fun v : ℕ =>
      OracleSimulation.run A (OracleSimulation.machine (Nat.unpair v).1)
        (Nat.unpair (Nat.unpair v).2).1 (Nat.unpair (Nat.unpair v).2).2) := by
    simpa [ComputableIn, RecursiveIn] using OracleSimulation.run_uniform_recursive A
  have hi : Primrec (fun p : α × ℕ =>
      Nat.pair code (Nat.pair (Encodable.encode p.1) p.2)) :=
    Primrec₂.natPair.comp (Primrec.const code)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)
  refine ⟨fun a stage =>
    (OracleSimulation.run A (OracleSimulation.machine code) (Encodable.encode a) stage).isSome,
    ?_, ?_⟩
  · change ComputableIn {oracleFunction A} (fun p : α × ℕ =>
      (OracleSimulation.run A (OracleSimulation.machine code) (Encodable.encode p.1) p.2).isSome)
    simpa only [Nat.unpair_pair] using
      RelativeComputable.comp Primrec.option_isSome.computableIn
        (RelativeComputable.comp hrun hi.computableIn)
  · intro a
    simp only [programAcceptsRelative, OracleJump.Halts, Option.isSome_iff_exists, Option.mem_def]

/-- Domains of genuine typed oracle-recursive partial functions are relatively
enumerable. This connects the bounded-recognizer API directly to Mathlib's
partial computation interface. -/
theorem REPredRelative.dom {A : Oracle} {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : RecursiveIn {oracleFunction A} f) :
    REPredRelative A (fun a => (f a).Dom) := by
  obtain ⟨code, hcode⟩ := OracleJump.partial_table hf
  apply (programAcceptsRelative_re A code (α := α)).of_eq
  intro a
  simpa [programAcceptsRelative] using hcode (Encodable.encode a)

/-- Every relative bounded recognizer has a finite oracle-program code. -/
theorem exists_programAcceptsRelative {A : Oracle} {α : Type*}
    [Primcodable α] [Inhabited α] {W : α → Prop} (hW : REPredRelative A W) :
    ∃ code : ℕ, ∀ a, programAcceptsRelative A code a ↔ W a := by
  obtain ⟨r, hr, hspec⟩ := hW
  let E (n stage : ℕ) : Option ℕ :=
    cond (r (RelativeComputable.decodeDefault n) stage) (some 0) none
  have hi : Primrec (fun p : ℕ × ℕ =>
      (RelativeComputable.decodeDefault (α := α) p.1, p.2)) :=
    (RelativeComputable.primrec_decodeDefault.comp Primrec.fst).pair Primrec.snd
  have ho : Primrec (fun b : Bool => cond b (some (0 : ℕ)) none) :=
    Primrec.cond Primrec.id (Primrec.const (some 0)) (Primrec.const none)
  have hE : ComputableIn₂ {oracleFunction A} E :=
    RelativeComputable.comp ho.computableIn (RelativeComputable.comp hr hi.computableIn)
  have htab := RelativeComputable.encode_recursive
    (RelativeComputable.comp hE Primrec.unpair.computableIn)
  obtain ⟨code, hcode⟩ := OracleJump.partial_table (RelativeSearch.search_recursive htab)
  refine ⟨code, fun a => ?_⟩
  rw [programAcceptsRelative, hcode, RelativeSearch.search_dom, hspec]
  constructor
  · rintro ⟨stage, value, hv⟩
    refine ⟨stage, ?_⟩
    cases hs : r a stage <;> simp_all [E]
  · rintro ⟨stage, hs⟩
    exact ⟨stage, 0, by simp [E, hs]⟩

/-- A relatively effective open set is a union of cylinders enumerable in the oracle. -/
def IsEffectivelyOpenRelative (A : Oracle) (U : Set Cantor) : Prop :=
  ∃ W : List Bool → Prop, REPredRelative A W ∧ U = cylinderUnion W

/-- The level and cylinder indices are enumerated uniformly using the same oracle. -/
def IsUniformlyEffectivelyOpenRelative (A : Oracle) (U : ℕ → Set Cantor) : Prop :=
  ∃ W : ℕ × List Bool → Prop, REPredRelative A W ∧
    ∀ n, U n = cylinderUnion (fun s => W (n, s))

namespace IsEffectivelyOpenRelative

theorem isOpen {A : Oracle} {U : Set Cantor} (hU : IsEffectivelyOpenRelative A U) :
    IsOpen U := by
  obtain ⟨W, _, rfl⟩ := hU
  exact isOpen_cylinderUnion W

theorem measurableSet {A : Oracle} {U : Set Cantor} (hU : IsEffectivelyOpenRelative A U) :
    MeasurableSet U := hU.isOpen.measurableSet

theorem transfer {A B : Oracle} {U : Set Cantor} (hU : IsEffectivelyOpenRelative A U)
    (hAB : Reduces A B) : IsEffectivelyOpenRelative B U := by
  obtain ⟨W, hW, h⟩ := hU
  exact ⟨W, hW.transfer hAB, h⟩

theorem relative {A : Oracle} {U : Set Cantor} (hU : IsEffectivelyOpen U) :
    IsEffectivelyOpenRelative A U := by
  obtain ⟨W, hW, h⟩ := hU
  exact ⟨W, REPredRelative.of_rePred hW, h⟩

theorem iff_of_computable {A : Oracle} (hA : Computable A) {U : Set Cantor} :
    IsEffectivelyOpenRelative A U ↔ IsEffectivelyOpen U := by
  constructor
  · rintro ⟨W, hW, h⟩
    exact ⟨W, (REPredRelative.iff_of_computable hA).mp hW, h⟩
  · exact relative

@[simp] theorem zeroOracle_iff {U : Set Cantor} :
    IsEffectivelyOpenRelative zeroOracle U ↔ IsEffectivelyOpen U :=
  iff_of_computable computable_zeroOracle

end IsEffectivelyOpenRelative

namespace IsUniformlyEffectivelyOpenRelative

theorem level {A : Oracle} {U : ℕ → Set Cantor}
    (hU : IsUniformlyEffectivelyOpenRelative A U) (n : ℕ) :
    IsEffectivelyOpenRelative A (U n) := by
  obtain ⟨W, hW, h⟩ := hU
  exact ⟨fun s => W (n, s),
    hW.comp ((Primrec.const n).pair Primrec.id).computableIn, h n⟩

theorem transfer {A B : Oracle} {U : ℕ → Set Cantor}
    (hU : IsUniformlyEffectivelyOpenRelative A U) (hAB : Reduces A B) :
    IsUniformlyEffectivelyOpenRelative B U := by
  obtain ⟨W, hW, h⟩ := hU
  exact ⟨W, hW.transfer hAB, h⟩

theorem relative {A : Oracle} {U : ℕ → Set Cantor} (hU : IsUniformlyEffectivelyOpen U) :
    IsUniformlyEffectivelyOpenRelative A U := by
  obtain ⟨W, hW, h⟩ := hU
  exact ⟨W, REPredRelative.of_rePred hW, h⟩

theorem iff_of_computable {A : Oracle} (hA : Computable A) {U : ℕ → Set Cantor} :
    IsUniformlyEffectivelyOpenRelative A U ↔ IsUniformlyEffectivelyOpen U := by
  constructor
  · rintro ⟨W, hW, h⟩
    exact ⟨W, (REPredRelative.iff_of_computable hA).mp hW, h⟩
  · exact relative

@[simp] theorem zeroOracle_iff {U : ℕ → Set Cantor} :
    IsUniformlyEffectivelyOpenRelative zeroOracle U ↔ IsUniformlyEffectivelyOpen U :=
  iff_of_computable computable_zeroOracle

end IsUniformlyEffectivelyOpenRelative

/-- The family of open sets enumerated by one oracle program. -/
def programOpenRelative (A : Oracle) (code n : ℕ) : Set Cantor :=
  cylinderUnion (fun s => programAcceptsRelative A code (n, s))

theorem programOpenRelative_uniform (A : Oracle) (code : ℕ) :
    IsUniformlyEffectivelyOpenRelative A (programOpenRelative A code) :=
  ⟨programAcceptsRelative A code, programAcceptsRelative_re A code, fun _ => rfl⟩

theorem isUniformlyEffectivelyOpenRelative_iff_exists_program {A : Oracle}
    {U : ℕ → Set Cantor} : IsUniformlyEffectivelyOpenRelative A U ↔
      ∃ code : ℕ, ∀ n, U n = programOpenRelative A code n := by
  constructor
  · rintro ⟨W, hW, hU⟩
    obtain ⟨code, hcode⟩ := exists_programAcceptsRelative hW
    refine ⟨code, fun n => ?_⟩
    rw [hU n]
    congr 1
    funext s
    exact propext (hcode (n, s)).symm
  · rintro ⟨code, hcode⟩
    have hU : U = programOpenRelative A code := funext hcode
    rw [hU]
    exact programOpenRelative_uniform A code

end Klr
