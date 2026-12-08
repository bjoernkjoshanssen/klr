module

public import Klr.Computability.Domination
public import Klr.Computability.RelativeBounded
public import Klr.Computability.RelativeWitness
public import Klr.Computability.ArithmeticHierarchy

/-!
# Dominating bounds approximate relative universal-existential predicates

For a relative computable Boolean relation, test the first `n` universal
instances using witnesses at most `f n`. If `f` dominates every total function
computable in the base oracle, this finite Boolean test converges to the full
universal-existential predicate. In the positive case, actual relative search
computes witnesses and their finite sums provide the dominated bound.
-/

@[expose] public section

namespace Klr.Computability.DominatingApproximation

open ArithmeticHierarchy

/-- A numerical universal-existential predicate presented by a Boolean relation. -/
def TotalRelation (r : ℕ → ℕ → Bool) (e : ℕ) : Prop :=
  ∀ u, ∃ v, r (Nat.pair e u) v = true

variable (r : ℕ → ℕ → Bool) (f : ℕ → ℕ)

/-- Test a finite initial segment using the current dominating bound. -/
def stage (e n : ℕ) : Bool :=
  (List.range n).all fun u =>
    (List.range (f n + 1)).any fun v => r (Nat.pair e u) v

theorem stage_eq_true_iff (e n : ℕ) :
    stage r f e n = true ↔ ∀ u, u < n → ∃ v, v ≤ f n ∧ r (Nat.pair e u) v = true := by
  simp only [stage, List.all_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff]

theorem stage_computableIn {E : Oracle}
    (hr : ComputableIn₂ {oracleFunction E} r)
    (hf : ComputableIn {oracleFunction E} f) :
    ComputableIn₂ {oracleFunction E} (stage r f) := by
  have hb : ComputableIn₂ {oracleFunction E}
      (fun p : ℕ × ℕ => fun v => r (Nat.pair p.1 p.2) v) :=
    RelativeComputable.comp₂ (f := r)
      (g := fun p : (ℕ × ℕ) × ℕ => Nat.pair p.1.1 p.1.2)
      (h := fun p : (ℕ × ℕ) × ℕ => p.2) hr
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)).computableIn ComputableIn.snd
  have hn : ComputableIn {oracleFunction E}
      (fun p : (ℕ × ℕ) × ℕ => f p.1.2 + 1) :=
    RelativeComputable.comp (f := Nat.succ)
      (g := fun p : (ℕ × ℕ) × ℕ => f p.1.2) ComputableIn.succ
      (RelativeComputable.comp (f := f) (g := fun p : (ℕ × ℕ) × ℕ => p.1.2)
        hf (Primrec.snd.comp Primrec.fst).computableIn)
  have ha : ComputableIn₂ {oracleFunction E}
      (fun p : ℕ × ℕ => fun u =>
        (List.range (f p.2 + 1)).any fun v => r (Nat.pair p.1 u) v) :=
    RelativeComputable.comp
      (f := fun p : (ℕ × ℕ) × ℕ =>
        (List.range p.2).any fun v => r (Nat.pair p.1.1 p.1.2) v)
      (g := fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.2), f p.1.2 + 1))
      (RelativeComputable.any_lt hb)
      (RelativeComputable.pair
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn hn)
  exact RelativeComputable.comp
    (f := fun p : (ℕ × ℕ) × ℕ => (List.range p.2).all fun u =>
      (List.range (f p.1.2 + 1)).any fun v => r (Nat.pair p.1.1 u) v)
    (g := fun p : ℕ × ℕ => (p, p.2))
    (RelativeComputable.all_lt ha) (Primrec.id.pair Primrec.snd).computableIn

/-- Domination supplies a convergence proof, without supplying a convergence
modulus or assuming any computation of the universal-existential predicate. -/
theorem stage_eventually_eq {A : Oracle}
    (hrA : ComputableIn₂ {oracleFunction A} r) (hdom : DominatesRelative A f) (e : ℕ) :
    ∃ N, ∀ n, N ≤ n →
      stage r f e n = predicateOracle (TotalRelation r) e := by
  classical
  by_cases ht : TotalRelation r e
  · have hr : ComputableIn₂ {oracleFunction A} (fun u v => r (Nat.pair e u) v) :=
      RelativeComputable.comp₂ (f := r)
        (g := fun p : ℕ × ℕ => Nat.pair e p.1)
        (h := fun p : ℕ × ℕ => p.2) hrA
        (Primrec₂.natPair.comp (Primrec.const e) Primrec.fst).computableIn
        ComputableIn.snd
    obtain ⟨g, hg, hgwitness⟩ := RelativeSearch.exists_computableIn_witness hr ht
    obtain ⟨N, hN⟩ := hdom (RelativeComputable.prefixSum g)
      (RelativeComputable.prefixSum_computableIn hg)
    refine ⟨N, fun n hn => ?_⟩
    have hs : stage r f e n = true := (stage_eq_true_iff r f e n).mpr fun u hu =>
      ⟨g u, (RelativeComputable.le_prefixSum g hu).trans (hN n hn), hgwitness u⟩
    simpa only [predicateOracle, ht, decide_true] using hs
  · obtain ⟨u, hu⟩ : ∃ u, ∀ v, r (Nat.pair e u) v ≠ true := by
      simpa only [TotalRelation, not_forall, not_exists] using ht
    refine ⟨u + 1, fun n hn => ?_⟩
    have hs : stage r f e n = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨v, _, hv⟩ := (stage_eq_true_iff r f e n).mp h u (by omega)
      exact hu v hv
    simpa only [predicateOracle, ht, decide_false] using hs

end Klr.Computability.DominatingApproximation
