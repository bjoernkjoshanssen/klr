module

public import Klr.Computability.RelativePredicates

/-!
# The double jump is a relative level-two arithmetic set

Finite searches give Boolean approximations to the first jump. Every fixed
finite oracle table, and hence every fixed bounded trial using that table,
eventually agrees with the true first jump. Halting in the first jump is
therefore an existential choice of a finite trial and a stabilization stage,
followed by a universal assertion about later stages. The matrix is computed
using only the original oracle.
-/

@[expose] public section

namespace Klr.Computability.DoubleJumpHierarchy

open Encodable OracleSimulation OracleJump ArithmeticHierarchy

/-- Whether one finite trial for the coded halting question returns a value. -/
def trialPresent (A : Oracle) (v z : ℕ) : Bool :=
  (run A (machine (Nat.unpair v).1) (Nat.unpair v).2 z).isSome

theorem trialPresent_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A} (trialPresent A) := by
  let f (t : ℕ) : ℕ := encode (run A (machine (Nat.unpair t).1)
    (Nat.unpair (Nat.unpair t).2).1 (Nat.unpair (Nat.unpair t).2).2)
  let g (p : ℕ × ℕ) : ℕ := Nat.pair (Nat.unpair p.1).1
    (Nat.pair (Nat.unpair p.1).2 p.2)
  have hr : ComputableIn {oracleFunction A} f :=
    RecursiveIn.iff_nat.mpr (run_uniform_recursive A)
  have hi : Primrec g :=
    Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
        Primrec.snd)
  have hd : Primrec (fun t : ℕ => ((decode (α := Option ℕ) t).getD none).isSome) :=
    Primrec.option_isSome.comp
      (Primrec.option_getD.comp Primrec.decode (Primrec.const none))
  have hc : ComputableIn {oracleFunction A} (fun p => f (g p)) :=
    RelativeComputable.comp (f := f) (g := g) hr hi.computableIn
  have hb : ComputableIn {oracleFunction A}
      (fun p => ((decode (α := Option ℕ) (f (g p))).getD none).isSome) :=
    RelativeComputable.comp
    (f := fun t : ℕ => ((decode (α := Option ℕ) t).getD none).isSome)
    (g := fun p : ℕ × ℕ => f (g p)) hd.computableIn hc
  apply RelativeComputable.of_eq hb
  intro p
  simp only [f, g, Nat.unpair_pair, encodek, Option.getD_some]
  rfl

/-- Search only the first `s` finite halting trials. -/
def jumpApprox (A : Oracle) (s v : ℕ) : Bool :=
  (List.range s).any (trialPresent A v)

theorem jumpApprox_true_iff (A : Oracle) (s v : ℕ) :
    jumpApprox A s v = true ↔ ∃ z < s, trialPresent A v z = true := by
  simp [jumpApprox, List.any_eq_true]

theorem jumpApprox_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A} (jumpApprox A) := by
  have ht : ComputableIn {oracleFunction A}
      (fun p : ℕ × ℕ => (List.range p.1).map (trialPresent A p.2)) :=
    RelativeComputable.comp
      (f := fun p : ℕ × ℕ => (List.range p.2).map (trialPresent A p.1))
      (g := fun p : ℕ × ℕ => (p.2, p.1))
      (RelativeComputable.tabulate (trialPresent_computableIn A))
      (Primrec.snd.pair Primrec.fst).computableIn
  have ha : Primrec (fun L : List Bool => L.any id) :=
    Primrec.list_any Primrec.id
      (Primrec.snd : Primrec (fun p : List Bool × Bool => p.2)).to₂
  apply RelativeComputable.of_eq (RelativeComputable.comp
    (f := fun L : List Bool => L.any id)
    (g := fun p : ℕ × ℕ => (List.range p.1).map (trialPresent A p.2))
    ha.computableIn ht)
  intro p
  simp [jumpApprox, List.any_map]

/-- Each Boolean approximation eventually has its actual jump value. -/
theorem jumpApprox_eventually_eq (A : Oracle) (v : ℕ) :
    ∃ N, ∀ s ≥ N, jumpApprox A s v = jump A v := by
  classical
  by_cases hh : Halts A (Nat.unpair v).1 (Nat.unpair v).2
  · have hj : jump A v = true := by simp [jump, hh]
    obtain ⟨z, a, ha⟩ := hh
    have hpresent : trialPresent A v z = true := by
      unfold trialPresent
      cases hr : run A (machine (Nat.unpair v).1) (Nat.unpair v).2 z with
      | none => simp [hr] at ha
      | some b => rfl
    refine ⟨z + 1, fun s hs => ?_⟩
    rw [hj]
    exact (jumpApprox_true_iff A s v).mpr ⟨z, by omega, hpresent⟩
  · refine ⟨0, fun s _ => ?_⟩
    have hj : jump A v = false := by simp [jump, hh]
    rw [hj]
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨z, _, hz⟩ := (jumpApprox_true_iff A s v).mp hp
    unfold trialPresent at hz
    cases hr : run A (machine (Nat.unpair v).1) (Nat.unpair v).2 z with
    | none => simp [hr] at hz
    | some a => exact hh ⟨z, a, by simp [hr]⟩

/-- The finite oracle table used at approximation stage `s`. -/
def approxTable (A : Oracle) (s m : ℕ) : List ℕ :=
  oraclePrefix (fun k => bit (jumpApprox A s k)) m

theorem approxTable_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A} (approxTable A) := by
  have he : ComputableIn₂ {oracleFunction A} (fun s k => bit (jumpApprox A s k)) :=
    RelativeComputable.comp (f := bit) (g := fun p : ℕ × ℕ => jumpApprox A p.1 p.2)
      bit_primrec.computableIn (jumpApprox_computableIn A)
  exact RelativeComputable.tabulate he

theorem approxTable_eventually_eq (A : Oracle) (m : ℕ) :
    ∃ N, ∀ s ≥ N, approxTable A s m = oraclePrefix (fun k => bit (jump A k)) m := by
  obtain ⟨N, hN⟩ := Approximates.finite_bounds
    (fun k s => jumpApprox A s k = jump A k) m
    (fun k _ => jumpApprox_eventually_eq A k)
  refine ⟨N, fun s hs => ?_⟩
  apply List.map_congr_left
  intro k hk
  exact congrArg bit (hN s hs k (List.mem_range.mp hk))

/-- A fixed bounded trial, run with the stage approximation to its oracle. -/
def trialApprox (A : Oracle) (v z s : ℕ) : Option ℕ :=
  run (fun k => jumpApprox A s k) (machine (Nat.unpair v).1) (Nat.unpair v).2 z

theorem trialApprox_computableIn (A : Oracle) :
    ComputableIn {oracleFunction A}
      (fun p : (ℕ × ℕ) × ℕ => trialApprox A p.1.1 p.1.2 p.2) := by
  let α := (ℕ × ℕ) × ℕ
  have hv : Primrec (fun p : α => (Nat.unpair p.1.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec (fun p : α => (Nat.unpair p.1.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : α => (Nat.unpair p.1.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have ht : Primrec (fun p : α => (Nat.unpair p.1.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have htable : ComputableIn {oracleFunction A}
      (fun p : α => encode (approxTable A p.2 (Nat.unpair p.1.2).1)) :=
    RelativeComputable.comp (f := fun L : List ℕ => encode L)
      (g := fun p : α => approxTable A p.2 (Nat.unpair p.1.2).1)
      Primrec.encode.computableIn
      (RelativeComputable.comp₂ (f := approxTable A)
        (g := fun p : α => p.2) (h := fun p : α => (Nat.unpair p.1.2).1)
        (approxTable_computableIn A) ComputableIn.snd hm.computableIn)
  have hinput : ComputableIn {oracleFunction A} (fun p : α =>
      (((Nat.unpair p.1.2).2, machine (Nat.unpair p.1.1).1),
        Nat.pair (encode (approxTable A p.2 (Nat.unpair p.1.2).1)) (Nat.unpair p.1.1).2)) :=
    RelativeComputable.pair (ht.pair (machine_primrec.comp hv)).computableIn
      (RelativeComputable.comp₂ (f := Nat.pair)
        (g := fun p : α => encode (approxTable A p.2 (Nat.unpair p.1.2).1))
        (h := fun p : α => (Nat.unpair p.1.1).2)
        Primrec₂.natPair.computableIn₂ htable hn.computableIn)
  exact RelativeComputable.comp
    (f := fun p : (ℕ × Nat.Partrec.Code) × ℕ => p.1.2.evaln p.1.1 p.2)
    (g := fun p : α =>
      (((Nat.unpair p.1.2).2, machine (Nat.unpair p.1.1).1),
        Nat.pair (encode (approxTable A p.2 (Nat.unpair p.1.2).1)) (Nat.unpair p.1.1).2))
    Nat.Partrec.Code.primrec_evaln.computableIn hinput

theorem trialApprox_eventually_eq (A : Oracle) (v z : ℕ) :
    ∃ N, ∀ s ≥ N, trialApprox A v z s =
      run (jump A) (machine (Nat.unpair v).1) (Nat.unpair v).2 z := by
  obtain ⟨N, hN⟩ := approxTable_eventually_eq A (Nat.unpair z).1
  refine ⟨N, fun s hs => ?_⟩
  change (machine (Nat.unpair v).1).evaln (Nat.unpair z).2
      (Nat.pair (encode (approxTable A s (Nat.unpair z).1)) (Nat.unpair v).2) = _
  rw [hN s hs]
  rfl

/-- The two quantifier blocks defining halting relative to the first jump. -/
theorem halts_jump_iff_stable (A : Oracle) (v : ℕ) :
    Halts (jump A) (Nat.unpair v).1 (Nat.unpair v).2 ↔
      ∃ z N, ∀ s, (trialApprox A v z (N + s)).isSome = true := by
  constructor
  · rintro ⟨z, a, ha⟩
    obtain ⟨N, hN⟩ := trialApprox_eventually_eq A v z
    refine ⟨z, N, fun s => ?_⟩
    rw [hN (N + s) (by omega)]
    cases hr : run (jump A) (machine (Nat.unpair v).1) (Nat.unpair v).2 z with
    | none => simp [hr] at ha
    | some b => rfl
  · rintro ⟨z, N, h⟩
    obtain ⟨M, hM⟩ := trialApprox_eventually_eq A v z
    have ht := h M
    rw [hM (N + M) (by omega)] at ht
    cases hr : run (jump A) (machine (Nat.unpair v).1) (Nat.unpair v).2 z with
    | none => simp [hr] at ht
    | some a => exact ⟨z, a, by simp [hr]⟩

/-- The recursive matrix, with its input and two quantifier blocks paired. -/
def matrix (A : Oracle) (q : ℕ) : Bool :=
  let outer := Nat.unpair q
  let data := Nat.unpair outer.1
  let witness := Nat.unpair data.2
  (trialApprox A data.1 witness.1 (witness.2 + outer.2)).isSome

theorem matrix_computableIn (A : Oracle) : ComputableIn {oracleFunction A} (matrix A) := by
  let f := Primrec.fst.comp Primrec.unpair
  let r := Primrec.snd.comp Primrec.unpair
  have hi : Primrec (fun q : ℕ =>
      (((Nat.unpair (Nat.unpair q).1).1,
        (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).1),
        (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).2 + (Nat.unpair q).2)) :=
    ((f.comp f).pair (f.comp (r.comp f))).pair
      (Primrec.nat_add.comp (r.comp (r.comp f)) r)
  exact RelativeComputable.comp (f := Option.isSome)
    (g := fun q : ℕ => trialApprox A (Nat.unpair (Nat.unpair q).1).1
      (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).1
      ((Nat.unpair (Nat.unpair (Nat.unpair q).1).2).2 + (Nat.unpair q).2))
    Primrec.option_isSome.computableIn
    (RelativeComputable.comp
      (f := fun p : (ℕ × ℕ) × ℕ => trialApprox A p.1.1 p.1.2 p.2)
      (g := fun q : ℕ =>
        (((Nat.unpair (Nat.unpair q).1).1,
          (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).1),
          (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).2 + (Nat.unpair q).2))
      (trialApprox_computableIn A) hi.computableIn)

end DoubleJumpHierarchy

namespace OracleJump

open ArithmeticHierarchy DoubleJumpHierarchy

/-- The concrete second jump has an actual relative Σ² definition. -/
theorem halts_jump_sigma_two (A : Oracle) :
    Sigma A 2 (fun v => Halts (jump A) (Nat.unpair v).1 (Nat.unpair v).2) := by
  have hm : RecursivePred A (fun q => matrix A q = true) :=
    recursivePred_of_computableIn_bool (matrix_computableIn A)
  apply (exists_form (n := 1) (forall_form (n := 0) hm)).congr
  intro v
  simp only [matrix, Nat.unpair_pair]
  rw [halts_jump_iff_stable]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(Nat.unpair w).1, (Nat.unpair w).2, hw⟩
  · rintro ⟨z, N, h⟩
    exact ⟨Nat.pair z N, by simpa only [Nat.unpair_pair] using h⟩

end OracleJump

end Klr.Computability
