module

public import Klr.Computability.OracleEnumerationParameter

/-!
# Relative recursion with parameters

The fixed-point construction uses the actual single-valued evaluator and its
proved s-m-n property. For each fixed oracle and relative partial recursive
body, it produces an ordinary computable family of self-referential indices.
The diagonal specialization is the form needed by Arslanov's argument.
-/

@[expose] public section

namespace Klr.Computability.OracleEnumeration

private def fixedPointInput (s : ℕ → ℕ → ℕ) (p : ℕ) : ℕ :=
  let xe := Nat.unpair (Nat.unpair p).1
  Nat.pair xe.2 (Nat.pair (s xe.1 (Nat.pair xe.1 xe.2)) (Nat.unpair p).2)

private theorem fixedPointInput_computable {s : ℕ → ℕ → ℕ} (hs : Computable₂ s) :
    Computable (fixedPointInput s) := by
  have hx : Computable (fun p : ℕ => (Nat.unpair (Nat.unpair p).1).1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have he : Computable (fun p : ℕ => (Nat.unpair (Nat.unpair p).1).2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hn : Computable (fun p : ℕ => (Nat.unpair p).2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  have hc := hs.comp hx (Primrec₂.natPair.to_comp.comp hx he)
  exact Primrec₂.natPair.to_comp.comp he (Primrec₂.natPair.to_comp.comp hc hn)

/-- Kleene's relative recursion theorem with an ordinary computable parameter
map, for each fixed oracle and uniformly relative partial recursive body. -/
theorem exists_parameterized_fixed_point {A : Oracle} {ψ : ℕ → ℕ → ℕ →. ℕ}
    (hψ : Nat.RecursiveIn {oracleFunction A} (fun p =>
      ψ (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2)) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ e n, eval A (b e) n = ψ e (b e) n := by
  obtain ⟨s, hs, hspec⟩ := exists_parameterizer A
  let F (p : ℕ) : Part ℕ :=
    let xe := Nat.unpair (Nat.unpair p).1
    ψ xe.2 (s xe.1 (Nat.pair xe.1 xe.2)) (Nat.unpair p).2
  have hF : Nat.RecursiveIn {oracleFunction A} F := by
    apply (Nat.RecursiveIn.comp hψ
      (total_computable (fixedPointInput_computable hs))).of_eq
    intro p
    change (Part.some (fixedPointInput s p)).bind _ = _
    rw [Part.bind_some]
    simp only [fixedPointInput, Nat.unpair_pair]
    rfl
  obtain ⟨c, hc⟩ := exists_code hF
  let b (e : ℕ) := s c (Nat.pair c e)
  have hb : Computable b := hs.comp (Computable.const c)
    (Primrec₂.natPair.comp (Primrec.const c) Primrec.id).to_comp
  refine ⟨b, hb, fun e n => ?_⟩
  change eval A (s c (Nat.pair c e)) n = _
  rw [hspec, hc]
  simp only [F, Nat.unpair_pair]
  rfl

/-- A uniformly relative partial recursive binary body can refer to its own
diagonal index through an ordinary computable family of fixed points. -/
theorem exists_diagonal_fixed_point {A : Oracle} {ψ : ℕ → ℕ →. ℕ}
    (hψ : Nat.RecursiveIn {oracleFunction A}
      (fun p => ψ (Nat.unpair p).1 (Nat.unpair p).2)) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ e, eval A (b e) (b e) = ψ e (b e) := by
  have hi : Primrec (fun p : ℕ => Nat.pair (Nat.unpair p).1
      (Nat.unpair (Nat.unpair p).2).1) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hh : Nat.RecursiveIn {oracleFunction A} (fun p =>
      (fun e z (_ : ℕ) => ψ e z) (Nat.unpair p).1
        (Nat.unpair (Nat.unpair p).2).1 (Nat.unpair (Nat.unpair p).2).2) := by
    apply (Nat.RecursiveIn.comp hψ (total_primrec hi)).of_eq
    intro p
    change (Part.some (Nat.pair _ _)).bind _ = _
    rw [Part.bind_some, Nat.unpair_pair]
  obtain ⟨b, hb, hfixed⟩ := exists_parameterized_fixed_point
    (A := A) (ψ := fun e z (_ : ℕ) => ψ e z) hh
  exact ⟨b, hb, fun e => hfixed e (b e)⟩

end Klr.Computability.OracleEnumeration
