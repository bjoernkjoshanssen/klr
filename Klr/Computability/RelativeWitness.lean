module

public import Klr.Computability.RelativeComputable
public import Klr.Computability.RelativeSearch

/-!
# Selecting witnesses for total relative decidable relations

The selector is obtained by actual relative minimization. This small typed API
is useful both for convergence moduli decided by a jump and for witness bounds
in the proof that a dominating function computes a high degree.
-/

@[expose] public section

namespace Klr.Computability.RelativeSearch

open Encodable

theorem exists_computableIn_witness {O : Set (ℕ →. ℕ)} {r : ℕ → ℕ → Bool}
    (hr : ComputableIn₂ O r) (htotal : ∀ n, ∃ s, r n s = true) :
    ∃ g : ℕ → ℕ, ComputableIn O g ∧ ∀ n, r n (g n) = true := by
  let E (n s : ℕ) : Option ℕ := if r n s then some s else none
  have hc : Primrec (fun p : Bool × ℕ => if p.1 then some p.2 else none) :=
    (Primrec.cond Primrec.fst (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)).of_eq fun p => by cases p.1 <;> rfl
  have hE : ComputableIn₂ O E :=
    RelativeComputable.comp
      (f := fun p : Bool × ℕ => if p.1 then some p.2 else none)
      (g := fun p : ℕ × ℕ => (r p.1 p.2, p.2))
      hc.computableIn (RelativeComputable.pair hr ComputableIn.snd)
  have hencoded := RelativeComputable.encode_recursive
    (RelativeComputable.comp
      (f := fun p : ℕ × ℕ => E p.1 p.2)
      (g := Nat.unpair) hE Primrec.unpair.computableIn)
  apply exists_computableIn_selector (R := fun n value => r n value = true) hencoded
  · intro n s value h
    cases hs : r n s <;> simp_all [E]
  · intro n
    obtain ⟨s, hs⟩ := htotal n
    exact ⟨s, s, by simp [E, hs]⟩

end Klr.Computability.RelativeSearch
