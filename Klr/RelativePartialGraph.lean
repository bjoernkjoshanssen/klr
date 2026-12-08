module

public import Klr.RelativizedEffectiveOpen

/-!
# Enumerable graphs of relative partial computations

Run the computation and compare its returned value with the proposed output.
The comparison diverges on disagreement, so its domain is exactly the graph.
The existing domain-enumeration theorem then supplies an actual oracle-computable
bounded recognizer for that graph.
-/

@[expose] public section

namespace Klr.REPredRelative

open _root_.Klr.Computability

/-- The value graph of an actual oracle-recursive partial numerical function
is relatively enumerable. -/
theorem graph {A : Oracle} {d : ℕ →. ℕ}
    (hd : Nat.RecursiveIn {oracleFunction A} d) :
    REPredRelative A (fun p : ℕ × ℕ => p.2 ∈ d p.1) := by
  let guard (n : ℕ) : Option ℕ :=
    if (Nat.unpair n).1 = (Nat.unpair n).2 then some 0 else none
  have hguard : Computable guard := by
    exact (Primrec.cond
      (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)) (Primrec.const (some 0))
      (Primrec.const none)).to_comp.of_eq fun n => by simp [guard, Bool.cond_eq_ite]
  have hg : Nat.RecursiveIn {oracleFunction A}
      (fun n => (guard n : Part ℕ)) :=
    RecursiveIn.iff_nat.mp (Computable.ofOption hguard).recursiveIn
  have hi : Nat.RecursiveIn {oracleFunction A}
      (fun n => d (Nat.unpair n).1) :=
    (Nat.RecursiveIn.comp hd
      (total_primrec (Primrec.fst.comp Primrec.unpair))).of_eq
        fun n => Part.bind_some (Nat.unpair n).1 d
  have hp := Nat.RecursiveIn.pair hi
    (total_primrec (Primrec.snd.comp Primrec.unpair))
  have hc := Nat.RecursiveIn.comp hg hp
  have hdom := REPredRelative.dom (RecursiveIn.iff_nat.mpr hc)
  apply (hdom.comp Primrec₂.natPair.computableIn).of_eq
  intro p
  simp only [Nat.unpair_pair]
  change ((Nat.pair <$> d p.1 <*> Part.some p.2).bind
    (fun n => (guard n : Part ℕ))).Dom ↔ p.2 ∈ d p.1
  rcases Part.eq_none_or_eq_some (d p.1) with he | ⟨v, he⟩
  · simp [he, Seq.seq]
  · simp only [he, Part.map_some, Seq.seq]
    by_cases hv : v = p.2
    · simp [guard, hv]
    · simp [guard, hv, Ne.symm hv]

end Klr.REPredRelative
