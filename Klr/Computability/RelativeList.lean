module

public import Klr.Computability.RelativeComputable
public import Mathlib.Computability.Primrec.List

/-!
# Finite list folds with an oracle

A total relative computation can be iterated over a finite list without
strengthening its oracle. This is used to replay finite betting transcripts.
-/

@[expose] public section

namespace Klr.Computability.RelativeComputable

variable {α σ : Type*} [Primcodable α] [Primcodable σ]
  [Inhabited α] [Inhabited σ] {O : Set (ℕ →. ℕ)}

theorem list_foldl {f : σ → α → σ} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O (fun (s : σ) (l : List α) => l.foldl f s) := by
  let run (p : σ × List α) (n : ℕ) : σ :=
    Nat.rec p.1 (fun i s => f s (p.2.getD i default)) n
  have hi : Primrec (fun p : (σ × List α) × (ℕ × σ) =>
      (p.1.2, p.2.1)) :=
    (Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)
  have ha : ComputableIn O (fun p : (σ × List α) × (ℕ × σ) =>
      p.1.2.getD p.2.1 default) :=
    comp (Primrec.list_getD default).computableIn₂ hi.computableIn
  have hs : ComputableIn O (fun p : (σ × List α) × (ℕ × σ) =>
      f p.2.2 (p.1.2.getD p.2.1 default)) :=
    comp₂ hf (Primrec.snd.comp Primrec.snd).computableIn ha
  have hr : ComputableIn₂ O run := nat_rec
    (f := fun p : σ × List α => p.1)
    (g := fun p i s => f s (p.2.getD i default)) ComputableIn.fst hs
  have hx : Primrec (fun p : σ × List α => (p, p.2.length)) :=
    Primrec.id.pair (Primrec.list_length.comp Primrec.snd)
  apply of_eq (comp hr hx.computableIn)
  rintro ⟨s, l⟩
  have he : ∀ n, n ≤ l.length → run (s, l) n = (l.take n).foldl f s := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < l.length := by omega
      change f (run (s, l) n) (l.getD n default) = _
      rw [ih (by omega), List.take_succ_eq_append_getElem hlt]
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simpa using he l.length le_rfl

end Klr.Computability.RelativeComputable
