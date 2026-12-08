module

public import Klr.RelativizedMartinLof

/-!
# Finite candidates for oracle program enumerations

A single natural stage dovetails a finite binary word with a bounded oracle
simulation. This produces an actual uniform oracle-computable stream of
optional cylinder names for every program and level. No decision about whether
the program enumerates a valid test is made here.
-/

@[expose] public section

namespace Klr

open _root_.Klr.Computability

namespace RelativeOpenStages

/-- The word attempted at a dovetailing stage. -/
def word (s : ℕ) : List Bool :=
  RelativeComputable.decodeDefault (Nat.unpair s).1

theorem word_primrec : Primrec word :=
  RelativeComputable.primrec_decodeDefault.comp (Primrec.fst.comp Primrec.unpair)

/-- A bounded acceptance event contributes one cylinder, and otherwise none. -/
def candidate (A : Oracle) (code n s : ℕ) : Option (List Bool) :=
  if (OracleSimulation.run A (OracleSimulation.machine code)
      (Encodable.encode (n, word s)) (Nat.unpair s).2).isSome then
    some (word s)
  else none

theorem candidate_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A}
      (fun p : ℕ × ℕ => candidate A p.1 p.2) := by
  have hrun : ComputableIn {oracleFunction A} (fun v : ℕ =>
      OracleSimulation.run A (OracleSimulation.machine (Nat.unpair v).1)
        (Nat.unpair (Nat.unpair v).2).1 (Nat.unpair (Nat.unpair v).2).2) := by
    simpa [ComputableIn, RecursiveIn] using OracleSimulation.run_uniform_recursive A
  have hi : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      Nat.pair p.1.1 (Nat.pair (Encodable.encode (p.1.2, word p.2)) (Nat.unpair p.2).2)) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp
        (Primrec.encode.comp
          ((Primrec.snd.comp Primrec.fst).pair (word_primrec.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have ha : ComputableIn {oracleFunction A} (fun p : (ℕ × ℕ) × ℕ =>
      (OracleSimulation.run A (OracleSimulation.machine p.1.1)
        (Encodable.encode (p.1.2, word p.2)) (Nat.unpair p.2).2).isSome) := by
    simpa only [Nat.unpair_pair] using
      RelativeComputable.comp Primrec.option_isSome.computableIn
        (RelativeComputable.comp hrun hi.computableIn)
  have hc : Primrec (fun p : Bool × List Bool =>
      if p.1 then some p.2 else none) :=
    (Primrec.cond Primrec.fst (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)).of_eq fun p => by cases p.1 <;> rfl
  exact RelativeComputable.comp hc.computableIn
    (RelativeComputable.pair ha (word_primrec.comp Primrec.snd).computableIn)

theorem candidate_sound {A : Oracle} {code n s : ℕ} {σ : List Bool}
    (h : candidate A code n s = some σ) : programAcceptsRelative A code (n, σ) := by
  unfold candidate at h
  split at h
  next hs =>
    have hw : word s = σ := Option.some.inj h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨(Nat.unpair s).2, v, by simpa [hw] using hv⟩
  next hs => contradiction

theorem candidate_complete {A : Oracle} {code n : ℕ} {σ : List Bool}
    (h : programAcceptsRelative A code (n, σ)) :
    ∃ s, candidate A code n s = some σ := by
  obtain ⟨s, v, hv⟩ := h
  refine ⟨Nat.pair (Encodable.encode σ) s, ?_⟩
  have hw : word (Nat.pair (Encodable.encode σ) s) = σ := by
    simp [word]
  simp only [candidate, Nat.unpair_pair, hw]
  have hh : (OracleSimulation.run A (OracleSimulation.machine code)
      (Encodable.encode (n, σ)) s).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨v, hv⟩
  change (if (OracleSimulation.run A (OracleSimulation.machine code)
    (Encodable.encode (n, σ)) s).isSome then some σ else none) = some σ
  rw [ite_eq_left hh]

theorem candidate_exists_iff (A : Oracle) (code n : ℕ) (σ : List Bool) :
    (∃ s, candidate A code n s = some σ) ↔ programAcceptsRelative A code (n, σ) :=
  ⟨fun ⟨_, h⟩ => candidate_sound h, candidate_complete⟩

end RelativeOpenStages

/-- A uniform oracle-computable sequence of finite cylinder lists is a
uniformly relatively effective open family after taking its stage union. -/
theorem isUniformlyEffectivelyOpenRelative_of_stages {A : Oracle}
    (stage : ℕ → ℕ → List (List Bool))
    (hs : ComputableIn₂ {oracleFunction A} stage) :
    IsUniformlyEffectivelyOpenRelative A
      (fun n => ⋃ s, cylinderUnion (fun σ => σ ∈ stage n s)) := by
  let member (σ : List Bool) (L : List (List Bool)) : Bool :=
    L.any fun τ => decide (τ = σ)
  have hm : Primrec₂ member :=
    Primrec.list_any Primrec.snd
      ((Primrec.eq.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂)
  have hi : Primrec (fun p : (ℕ × List Bool) × ℕ => (p.1.1, p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hr : ComputableIn₂ {oracleFunction A}
      (fun p : ℕ × List Bool => fun s => member p.2 (stage p.1 s)) :=
    RelativeComputable.comp₂ hm.computableIn₂
      (Primrec.snd.comp Primrec.fst).computableIn
      (RelativeComputable.comp hs hi.computableIn)
  refine ⟨fun p => ∃ s, p.2 ∈ stage p.1 s,
    ⟨fun p s => member p.2 (stage p.1 s), hr, ?_⟩, ?_⟩
  · intro p
    simp [member, List.any_eq_true]
  · intro n
    ext X
    simp only [Set.mem_iUnion, cylinderUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, σ, hσ, hX⟩
      exact ⟨σ, ⟨s, hσ⟩, hX⟩
    · rintro ⟨σ, ⟨s, hσ⟩, hX⟩
      exact ⟨s, σ, hσ, hX⟩

end Klr
