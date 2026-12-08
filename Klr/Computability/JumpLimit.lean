module

public import Klr.Computability.RelativePredicates
public import Klr.Computability.RelativeWitness

/-!
# The jump computes convergent Boolean approximations

For a uniformly `E`-computable Boolean table whose rows eventually stabilize,
the limit is computable in `E'`. The jump decides whether a proposed stage has
any later disagreement. Actual relative search selects a stable stage, so no
computable convergence modulus is assumed.
-/

@[expose] public section

namespace Klr.Computability.OracleJump

open ArithmeticHierarchy

/-- A row never changes after this stage. -/
def StableFrom (a : ℕ → ℕ → Bool) (e n : ℕ) : Prop :=
  ∀ k, a e (n + k) = a e n

theorem stableFrom_recursive_jump {E : Oracle} {a : ℕ → ℕ → Bool}
    (ha : ComputableIn₂ {oracleFunction E} a) :
    RecursivePred (jump E) (fun p => StableFrom a (Nat.unpair p).1 (Nat.unpair p).2) := by
  have he : Primrec (fun v : ℕ => (Nat.unpair (Nat.unpair v).1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hn : Primrec (fun v : ℕ => (Nat.unpair (Nat.unpair v).1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hk : Primrec (fun v : ℕ => (Nat.unpair v).2) := Primrec.snd.comp Primrec.unpair
  have hl : ComputableIn {oracleFunction E} (fun v : ℕ =>
      a (Nat.unpair (Nat.unpair v).1).1
        ((Nat.unpair (Nat.unpair v).1).2 + (Nat.unpair v).2)) :=
    RelativeComputable.comp (f := fun p : ℕ × ℕ => a p.1 p.2)
      (g := fun v : ℕ => ((Nat.unpair (Nat.unpair v).1).1,
        (Nat.unpair (Nat.unpair v).1).2 + (Nat.unpair v).2))
      ha (he.pair (Primrec.nat_add.comp hn hk)).computableIn
  have hr : ComputableIn {oracleFunction E} (fun v : ℕ =>
      a (Nat.unpair (Nat.unpair v).1).1 (Nat.unpair (Nat.unpair v).1).2) :=
    RelativeComputable.comp (f := fun p : ℕ × ℕ => a p.1 p.2)
      (g := fun v : ℕ => ((Nat.unpair (Nat.unpair v).1).1,
        (Nat.unpair (Nat.unpair v).1).2)) ha (he.pair hn).computableIn
  have hb := RelativeComputable.comp₂
    (f := fun b c : Bool => decide (b = c)) Primrec.eq.decide.computableIn₂ hl hr
  have hbase : RecursivePred E (fun v =>
      a (Nat.unpair (Nat.unpair v).1).1
        ((Nat.unpair (Nat.unpair v).1).2 + (Nat.unpair v).2) =
      a (Nat.unpair (Nat.unpair v).1).1 (Nat.unpair (Nat.unpair v).1).2) :=
    (recursivePred_of_computableIn_bool hb).congr fun _ => by simp
  exact (forall_recursive_jump hbase).congr fun p => by
    simp only [Nat.unpair_pair, StableFrom]

/-- Pointwise eventual stabilization of a relative computable Boolean table
puts its limit below the jump of that same oracle. -/
theorem computableIn_of_eventually_eq {E : Oracle} {a : ℕ → ℕ → Bool} {b : Oracle}
    (ha : ComputableIn₂ {oracleFunction E} a)
    (hlim : ∀ e, ∃ N, ∀ n, N ≤ n → a e n = b e) :
    ComputableIn {oracleFunction (jump E)} b := by
  let r (e n : ℕ) : Bool :=
    predicateOracle (fun p => StableFrom a (Nat.unpair p).1 (Nat.unpair p).2) (Nat.pair e n)
  have hr : ComputableIn₂ {oracleFunction (jump E)} r :=
    RelativeComputable.comp
      (f := predicateOracle (fun p => StableFrom a (Nat.unpair p).1 (Nat.unpair p).2))
      (g := fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      (stableFrom_recursive_jump ha).computableIn Primrec₂.natPair.computableIn
  have htotal : ∀ e, ∃ n, r e n = true := by
    intro e
    obtain ⟨N, hN⟩ := hlim e
    refine ⟨N, ?_⟩
    have hs : StableFrom a e N :=
      fun k => (hN (N + k) (by omega)).trans (hN N le_rfl).symm
    simpa only [r, predicateOracle, Nat.unpair_pair, decide_eq_true_eq] using hs
  obtain ⟨g, hg, hspec⟩ := RelativeSearch.exists_computableIn_witness hr htotal
  have hgstable : ∀ e, StableFrom a e (g e) := by
    intro e
    simpa only [r, predicateOracle, Nat.unpair_pair, decide_eq_true_eq] using hspec e
  have hout : ComputableIn {oracleFunction (jump E)} (fun e => a e (g e)) :=
    RelativeComputable.comp
      (f := fun p : ℕ × ℕ => a p.1 p.2) (g := fun e => (e, g e))
      (RelativeComputable.transfer ha (reduces_jump E))
      (RelativeComputable.pair ComputableIn.id hg)
  apply RelativeComputable.of_eq hout
  intro e
  obtain ⟨N, hN⟩ := hlim e
  exact (hgstable e N).symm.trans (hN (g e + N) (by omega))

theorem reduces_of_eventually_eq {E : Oracle} {a : ℕ → ℕ → Bool} {b : Oracle}
    (ha : ComputableIn₂ {oracleFunction E} a)
    (hlim : ∀ e, ∃ N, ∀ n, N ≤ n → a e n = b e) : Reduces b (jump E) :=
  (reduces_iff_computableIn _ _).mpr (computableIn_of_eventually_eq ha hlim)

end Klr.Computability.OracleJump
