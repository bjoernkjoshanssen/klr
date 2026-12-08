module

public import Klr.Computability.Domination
public import Klr.Computability.DominatingApproximation
public import Klr.Computability.JumpLimit
public import Klr.Computability.DoubleJumpHierarchy

/-!
# A relative dominating function gives a high jump

If `E` computes `A` and a function eventually dominating every total
`A`-computable function, then `A'' ≤ E'`. Bounded witness checks turn every
relative Π₂ predicate into a convergent `E`-computable Boolean approximation;
the jump computes its limit. The final reduction uses the proved Σ₂
presentation of the actual double jump.

No totality-completeness or highness principle is assumed as an axiom.
-/

@[expose] public section

namespace Klr.Computability.OracleJump

open ArithmeticHierarchy

/-- Domination makes every relative Π₂ predicate decidable in `E'`. -/
theorem pi_two_recursive_jump_of_dominates {A E : Oracle} {f : ℕ → ℕ} {P : ℕ → Prop}
    (hAE : Reduces A E) (hf : ComputableIn {oracleFunction E} f)
    (hdom : DominatesRelative A f) (hP : Pi A 2 P) : RecursivePred (jump E) P := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨R, hR, hQR⟩ := hQ
  have hR' : RecursivePred A R := hR
  let r (p v : ℕ) : Bool := predicateOracle R (Nat.pair p v)
  have hr : ComputableIn₂ {oracleFunction A} r :=
    RelativeComputable.comp (f := predicateOracle R)
      (g := fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      hR'.computableIn Primrec₂.natPair.computableIn
  have he : ∀ e, P e ↔ DominatingApproximation.TotalRelation r e := by
    intro e
    rw [hPQ e]
    change (∀ u, Q (Nat.pair e u)) ↔ ∀ u, ∃ v, r (Nat.pair e u) v = true
    apply forall_congr'
    intro u
    rw [hQR (Nat.pair e u)]
    simp only [Bool.not_false, Quant, ↓reduceIte, r, predicateOracle, decide_eq_true_eq]
  have hstage := DominatingApproximation.stage_computableIn (r := r) (f := f)
    (RelativeComputable.transfer hr hAE) hf
  have hlim := DominatingApproximation.stage_eventually_eq (r := r) (f := f) hr hdom
  have hdec : RecursivePred (jump E) (DominatingApproximation.TotalRelation r) :=
    (recursivePred_iff_computableIn _ _).mpr (computableIn_of_eventually_eq hstage hlim)
  exact hdec.congr fun e => (he e).symm

/-- Negation gives the corresponding result for relative Σ₂ predicates. -/
theorem sigma_two_recursive_jump_of_dominates {A E : Oracle} {f : ℕ → ℕ} {P : ℕ → Prop}
    (hAE : Reduces A E) (hf : ComputableIn {oracleFunction E} f)
    (hdom : DominatesRelative A f) (hP : Sigma A 2 P) : RecursivePred (jump E) P := by
  have hneg : RecursivePred (jump E) (fun n => ¬P n) :=
    pi_two_recursive_jump_of_dominates hAE hf hdom hP.neg
  exact (recursive_not hneg).congr fun _ => not_not

/-- The relative highness theorem for an actual eventually dominating function. -/
theorem doubleJump_reduces_jump_of_dominating {A E : Oracle} {f : ℕ → ℕ}
    (hAE : Reduces A E) (hf : ComputableIn {oracleFunction E} f)
    (hdom : DominatesRelative A f) : Reduces (jump (jump A)) (jump E) := by
  have h := sigma_two_recursive_jump_of_dominates hAE hf hdom (halts_jump_sigma_two A)
  have hr := (recursivePred_iff_reduces _ _).mp h
  have he : predicateOracle (fun v => Halts (jump A) (Nat.unpair v).1 (Nat.unpair v).2) =
      jump (jump A) := by
    funext v
    rfl
  rw [he] at hr
  exact hr

end Klr.Computability.OracleJump
