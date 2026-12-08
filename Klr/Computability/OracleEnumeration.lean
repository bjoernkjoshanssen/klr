module

public import Klr.Computability.OracleSimulation
public import Klr.Computability.RelativeComputable

/-!
# A single-valued enumeration of oracle partial computations

An arbitrary ordinary program on finite oracle tables can give incompatible
outputs at different table lengths. The evaluator here selects its first
successful bounded trial by actual relative minimization. It is consequently
a genuine partial function, uniformly recursive in the oracle, and enumerates
every relative partial recursive function.

For programs obtained from sound finite approximations, every successful
trial agrees with the intended partial function. This fact is the bridge used
for completeness and for the subsequent parameterization theorem.
-/

@[expose] public section

namespace Klr.Computability.OracleEnumeration

open Encodable OracleSimulation

/-- The canonical first successful finite trial determines the unique output. -/
def eval (A : Oracle) (e n : ℕ) : Part ℕ :=
  RelativeSearch.search (fun n s => run A (machine e) n s) n

/-- Uniform evaluation of the numerical program and its input is recursive
in the same oracle. -/
theorem eval_recursive (A : Oracle) :
    Nat.RecursiveIn {oracleFunction A}
      (fun p => eval A (Nat.unpair p).1 (Nat.unpair p).2) := by
  let E (p s : ℕ) := run A (machine (Nat.unpair p).1) (Nat.unpair p).2 s
  have hi : Primrec (fun v : ℕ => Nat.pair (Nat.unpair (Nat.unpair v).1).1
      (Nat.pair (Nat.unpair (Nat.unpair v).1).2 (Nat.unpair v).2)) :=
    Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec₂.natPair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
        (Primrec.snd.comp Primrec.unpair))
  have hE : Nat.RecursiveIn {oracleFunction A}
      (fun v => Part.some (encode (E (Nat.unpair v).1 (Nat.unpair v).2))) := by
    apply (total_comp (run_uniform_recursive A) (total_primrec hi)).of_eq
    intro v
    simp only [Nat.unpair_pair]
    rfl
  exact (RelativeSearch.search_recursive hE).of_eq fun _ => rfl

theorem eval_code_recursive (A : Oracle) (e : ℕ) :
    Nat.RecursiveIn {oracleFunction A} (eval A e) := by
  have h := Nat.RecursiveIn.comp (eval_recursive A)
    (total_primrec (Primrec₂.natPair.comp (Primrec.const e) Primrec.id))
  apply h.of_eq
  intro n
  change (Part.some (Nat.pair e n)).bind _ = _
  rw [Part.bind_some, Nat.unpair_pair]

theorem diagonal_recursive (A : Oracle) :
    Nat.RecursiveIn {oracleFunction A} (fun e => eval A e e) := by
  have h := Nat.RecursiveIn.comp (eval_recursive A)
    (total_primrec (Primrec₂.natPair.comp Primrec.id Primrec.id))
  apply h.of_eq
  intro n
  change (Part.some (Nat.pair n n)).bind _ = _
  rw [Part.bind_some, Nat.unpair_pair]

theorem eval_dom (A : Oracle) (e n : ℕ) :
    (eval A e n).Dom ↔ ∃ s a, a ∈ run A (machine e) n s :=
  RelativeSearch.search_dom _ _

theorem eval_mem_trial {A : Oracle} {e n a : ℕ} (ha : a ∈ eval A e n) :
    ∃ s, a ∈ run A (machine e) n s :=
  RelativeSearch.search_spec ha

/-- A sound and eventually complete finite-table interpretation computes its
intended partial function under canonical first-success evaluation. -/
theorem eval_eq_of_approximates (A : Oracle) (c : Nat.Partrec.Code) (f : ℕ →. ℕ)
    (ha : ∀ n, Approximates (f n) (fun m =>
      c.eval (Nat.pair (encode (oraclePrefix (fun k => bit (A k)) m)) n))) :
    eval A (encode c) = f := by
  funext n
  apply Part.ext
  intro a
  have hsound : ∀ b, b ∈ eval A (encode c) n → b ∈ f n := by
    intro b hb
    obtain ⟨s, hs⟩ := eval_mem_trial hb
    rw [machine_encode] at hs
    exact (ha n).1 (Nat.unpair s).1 b (Nat.Partrec.Code.evaln_sound hs)
  constructor
  · exact hsound a
  · intro hf
    obtain ⟨m, hm⟩ := (ha n).2 a hf
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp (hm m le_rfl)
    have hd : (eval A (encode c) n).Dom := (eval_dom _ _ _).mpr
      ⟨Nat.pair m t, a, by simpa [run, trial] using ht⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd
    have he : b = a := Part.mem_unique (hsound b hb) hf
    exact he ▸ hb

/-- Every actual relative partial recursive function has a sound finite-table
ordinary program. The same program works for all inputs of that function. -/
theorem exists_finite_code {A : Oracle} {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {oracleFunction A} f) :
    ∃ c : Nat.Partrec.Code, ∀ n, Approximates (f n) (fun m =>
      c.eval (Nat.pair (encode (oraclePrefix (fun k => bit (A k)) m)) n)) := by
  obtain ⟨d, hd⟩ := OracleCode.exists_code hf
  have hp : Partrec₂ (fun L : List ℕ => fun n => OracleCode.eval (lookup L) d n) :=
    OracleCode.eval_partrec lookup_partrec d
  obtain ⟨c, hc⟩ := partrec_code hp
  refine ⟨c, fun n => ?_⟩
  have hc' : ∀ L n, c.eval (Nat.pair (encode L) n) = OracleCode.eval (lookup L) d n :=
    fun L n => hc (L, n)
  simp only [hc', ← hd]
  exact OracleCode.eval_approximates (prefix_approximates (fun k => bit (A k))) d n

/-- The single-valued numerical evaluator enumerates all partial recursive
functions relative to the fixed oracle. -/
theorem exists_code {A : Oracle} {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {oracleFunction A} f) : ∃ e, eval A e = f := by
  obtain ⟨c, hc⟩ := exists_finite_code hf
  exact ⟨encode c, eval_eq_of_approximates A c f hc⟩

end Klr.Computability.OracleEnumeration
