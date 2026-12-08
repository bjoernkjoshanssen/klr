module

public import Klr.Computability.DoubleJumpHierarchy
public import Klr.Computability.RelativeSearch

/-!
# The waiting computation in the relative completeness argument

An oracle program waits for a bounded witness that its parameter belongs to
the base jump, and then returns a defined value from a computable approximation.
If the approximation has a modulus computable in a stronger oracle, avoiding
these waiting computations bounds the stages at which jump members can enter.
That finite bound computes the jump. The self-reference needed to obtain the
avoidance hypothesis is supplied separately by the relative fixed-point theorem.
-/

@[expose] public section

namespace Klr.Computability.Arslanov

open OracleJump DoubleJumpHierarchy

theorem jumpApprox_mono {A : Oracle} {e s t : ℕ} (hst : s ≤ t)
    (hs : jumpApprox A s e = true) : jumpApprox A t e = true := by
  obtain ⟨z, hz, htrial⟩ := (jumpApprox_true_iff A s e).mp hs
  exact (jumpApprox_true_iff A t e).mpr ⟨z, hz.trans_le hst, htrial⟩

theorem jumpApprox_true {A : Oracle} {e s : ℕ}
    (hs : jumpApprox A s e = true) : jump A e = true := by
  obtain ⟨N, hN⟩ := jumpApprox_eventually_eq A e
  have h := jumpApprox_mono (Nat.le_max_left s N) hs
  rwa [hN (max s N) (Nat.le_max_right s N)] at h

/-- A bounded candidate waits until its first parameter has a jump witness. -/
def waitingStages (A : Oracle) (a : ℕ → ℕ → Option ℕ) (p s : ℕ) : Option ℕ :=
  cond (jumpApprox A s (Nat.unpair p).1) (a (Nat.unpair p).2 s) none

theorem waitingStages_computableIn {A : Oracle} {a : ℕ → ℕ → Option ℕ}
    (ha : ComputableIn₂ {oracleFunction A} a) :
    ComputableIn₂ {oracleFunction A} (waitingStages A a) := by
  have hfirst : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hsecond : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hj : ComputableIn {oracleFunction A}
      (fun p : ℕ × ℕ => jumpApprox A p.2 (Nat.unpair p.1).1) :=
    RelativeComputable.comp₂ (f := jumpApprox A)
      (g := fun p : ℕ × ℕ => p.2) (h := fun p : ℕ × ℕ => (Nat.unpair p.1).1)
      (jumpApprox_computableIn A) ComputableIn.snd hfirst.computableIn
  have hv : ComputableIn {oracleFunction A}
      (fun p : ℕ × ℕ => a (Nat.unpair p.1).2 p.2) :=
    RelativeComputable.comp₂ (f := a)
      (g := fun p : ℕ × ℕ => (Nat.unpair p.1).2) (h := fun p : ℕ × ℕ => p.2)
      ha hsecond.computableIn ComputableIn.snd
  have hc : Primrec₂ (fun (b : Bool) (v : Option ℕ) => cond b v none) :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  exact RelativeComputable.comp₂ (f := fun (b : Bool) (v : Option ℕ) => cond b v none)
    (g := fun p : ℕ × ℕ => jumpApprox A p.2 (Nat.unpair p.1).1)
    (h := fun p : ℕ × ℕ => a (Nat.unpair p.1).2 p.2) hc.computableIn₂ hj hv

/-- Search for the first defined candidate after the jump requirement is seen. -/
def waiting (A : Oracle) (a : ℕ → ℕ → Option ℕ) (e z : ℕ) : Part ℕ :=
  RelativeSearch.search (waitingStages A a) (Nat.pair e z)

theorem waiting_recursive {A : Oracle} {a : ℕ → ℕ → Option ℕ}
    (ha : ComputableIn₂ {oracleFunction A} a) :
    Nat.RecursiveIn {oracleFunction A}
      (fun p => waiting A a (Nat.unpair p).1 (Nat.unpair p).2) := by
  have he := RelativeComputable.encode_recursive
    (RelativeComputable.comp (f := fun p : ℕ × ℕ => waitingStages A a p.1 p.2)
      (g := Nat.unpair) (waitingStages_computableIn ha) Primrec.unpair.computableIn)
  simpa only [waiting, Nat.pair_unpair] using RelativeSearch.search_recursive he

/-- Avoidance of the waiting programs forces an effective finite bound on all
positive jump witnesses. This is the computational core of Arslanov's argument. -/
theorem jump_reduces_of_avoiding_wait {A C : Oracle}
    {a : ℕ → ℕ → Option ℕ} {h m b : ℕ → ℕ}
    (hAC : Reduces A C) (hm : ComputableIn {oracleFunction C} m) (hb : Computable b)
    (hmod : ∀ n s, m n ≤ s → a n s = some (h n))
    (havoid : ∀ e, h (b e) ∉ waiting A a e (b e)) :
    Reduces (jump A) C := by
  have heq : ∀ e, jumpApprox A (m (b e)) e = jump A e := by
    intro e
    cases hj : jump A e with
    | false =>
      apply Bool.eq_false_iff.mpr
      intro htrue
      have h := jumpApprox_true htrue
      simp [hj] at h
    | true =>
      by_contra hbounded
      have hlate : ∀ s, jumpApprox A s e = true → m (b e) ≤ s := by
        intro s hs
        by_contra hlt
        exact hbounded (jumpApprox_mono (by omega : s ≤ m (b e)) hs)
      obtain ⟨N, hN⟩ := jumpApprox_eventually_eq A e
      let s := max N (m (b e))
      have hjs : jumpApprox A s e = true := (hN s (Nat.le_max_left _ _)).trans hj
      have hsuccess : h (b e) ∈ waitingStages A a (Nat.pair e (b e)) s := by
        simp only [waitingStages, Nat.unpair_pair, hjs, Bool.cond_true]
        rw [hmod _ _ (Nat.le_max_right _ _)]
        simp
      have hdom : (waiting A a e (b e)).Dom :=
        (RelativeSearch.search_dom _ _).mpr ⟨s, h (b e), hsuccess⟩
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨t, ht⟩ := RelativeSearch.search_spec hv
      have hjt : jumpApprox A t e = true := by
        cases hx : jumpApprox A t e <;>
          simp_all only [waitingStages, Nat.unpair_pair, Bool.cond_false, Option.not_mem_none]
      have ha : a (b e) t = some (h (b e)) := hmod _ _ (hlate t hjt)
      have he : v = h (b e) := by
        symm
        simpa only [waitingStages, Nat.unpair_pair, hjt, Bool.cond_true, ha,
          Option.mem_some_iff] using ht
      exact havoid e (he ▸ hv)
  have hmb : ComputableIn {oracleFunction C} (fun e => m (b e)) :=
    RelativeComputable.comp hm hb.computableIn
  have hc : ComputableIn {oracleFunction C} (fun e => jumpApprox A (m (b e)) e) :=
    RelativeComputable.comp₂ (f := jumpApprox A) (g := fun e => m (b e))
      (h := fun e : ℕ => e)
      (RelativeComputable.transfer (jumpApprox_computableIn A) hAC) hmb ComputableIn.id
  exact (reduces_iff_computableIn _ _).mpr (RelativeComputable.of_eq hc heq)

end Klr.Computability.Arslanov
