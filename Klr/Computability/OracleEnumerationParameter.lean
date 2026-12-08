module

public import Klr.Computability.OracleEnumeration

/-!
# Parameterization of the single-valued oracle enumeration

For each fixed oracle, its universal evaluator has a sound finite-table
ordinary implementation. Parameterizing that implementation, rather than an
arbitrary raw trial program, preserves the chosen output. The resulting
parameterizer is ordinary computable. Its finite program may depend
nonuniformly on the fixed oracle; no uniform choice across oracles is asserted
or needed by the relative fixed-point theorem.
-/

@[expose] public section

namespace Klr.Computability.OracleEnumeration

open Encodable OracleSimulation

/-- Rearrange a parameter pair and a finite-table input for a universal interpreter. -/
private def parameterInput (p : ℕ) : ℕ :=
  let ea := Nat.unpair (Nat.unpair p).1
  let Ln := Nat.unpair (Nat.unpair p).2
  Nat.pair Ln.1 (Nat.pair ea.1 (Nat.pair ea.2 Ln.2))

private theorem parameterInput_primrec : Primrec parameterInput := by
  let l := Primrec.fst.comp Primrec.unpair
  let r := Primrec.snd.comp Primrec.unpair
  exact Primrec₂.natPair.comp (l.comp r)
    (Primrec₂.natPair.comp (l.comp l) (Primrec₂.natPair.comp (r.comp l) (r.comp r)))

/-- The s-m-n property for each fixed oracle. Its ordinary computable
parameterizer is obtained from a sound finite-table universal interpreter. -/
theorem exists_parameterizer (A : Oracle) :
    ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
      ∀ e a n, eval A (s e a) n = eval A e (Nat.pair a n) := by
  obtain ⟨d, hd⟩ := exists_finite_code (eval_recursive A)
  have hp : Partrec (fun p : ℕ => d.eval (parameterInput p)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const d) parameterInput_primrec.to_comp
  obtain ⟨q, hq⟩ := partrec_code hp
  have hq' : ∀ p : ℕ, q.eval p = d.eval (parameterInput p) := hq
  let s (e a : ℕ) : ℕ := encode (q.curry (Nat.pair e a))
  have hs : Computable₂ s :=
    (Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const q)
        Primrec₂.natPair)).to_comp
  refine ⟨s, hs, fun e a => ?_⟩
  have hc : ∀ (L : List ℕ) n, (q.curry (Nat.pair e a)).eval (Nat.pair (encode L) n) =
      d.eval (Nat.pair (encode L) (Nat.pair e (Nat.pair a n))) := by
    intro L n
    rw [Nat.Partrec.Code.eval_curry, hq']
    simp only [parameterInput, Nat.unpair_pair]
  have ha : ∀ n, Approximates (eval A e (Nat.pair a n))
      (fun m => (q.curry (Nat.pair e a)).eval
        (Nat.pair (encode (oraclePrefix (fun k => bit (A k)) m)) n)) := by
    intro n
    simpa only [hc, Nat.unpair_pair] using hd (Nat.pair e (Nat.pair a n))
  exact congrFun (eval_eq_of_approximates A (q.curry (Nat.pair e a))
    (fun n => eval A e (Nat.pair a n)) ha)

end Klr.Computability.OracleEnumeration
