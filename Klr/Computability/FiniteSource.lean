module

public import Klr.Computability.Join
public import Klr.ComputableRational
public import Klr.ComputableNonrandom
public import Mathlib.Data.List.GetD

/-!
# Bounded simulation with a finite source oracle

The even coordinates of a joined oracle are obtained from the available oracle
`A`; odd coordinates come from a finite source word. Genuine oracle programs
are compiled to ordinary partial programs on these finite tables. Searching
all shorter source prefixes preserves a successful computation when additional
source bits arrive.
-/

@[expose] public section

namespace Klr.Computability.FiniteSource

open Encodable OracleSimulation

local instance : Encodable ℚ := (inferInstance : Primcodable ℚ).toEncodable

/-- One entry of a finite joined-oracle table. -/
def entry (A : Oracle) (u : List Bool) (k : ℕ) : ℕ :=
  bit (cond k.bodd (u.getD (k / 2) false) (A (k / 2)))

/-- The table contains exactly as many source bits as the supplied word. -/
def table (A : Oracle) (u : List Bool) : List ℕ :=
  (List.range (2 * u.length)).map (entry A u)

theorem entry_computableIn (A : Oracle) :
    ComputableIn₂ {oracleFunction A} (entry A) := by
  have hi : Primrec (fun p : List Bool × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hs : Primrec (fun p : List Bool × ℕ => p.1.getD (p.2 / 2) false) :=
    (Primrec.list_getD false).comp Primrec.fst hi
  have ha : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ => A (p.2 / 2)) :=
    RelativeComputable.comp (f := A) (g := fun p : List Bool × ℕ => p.2 / 2)
      (computableIn_oracle A) hi.computableIn
  have hc : Primrec (fun p : Bool × (Bool × Bool) => cond p.1 p.2.1 p.2.2) :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hp : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ =>
      (p.2.bodd, (p.1.getD (p.2 / 2) false, A (p.2 / 2)))) :=
    RelativeComputable.pair (Primrec.nat_bodd.comp Primrec.snd).computableIn
      (RelativeComputable.pair hs.computableIn ha)
  exact RelativeComputable.comp
    (f := fun p : Bool × (Bool × Bool) => bit (cond p.1 p.2.1 p.2.2))
    (g := fun p : List Bool × ℕ =>
      (p.2.bodd, (p.1.getD (p.2 / 2) false, A (p.2 / 2))))
    (bit_primrec.comp hc).computableIn hp

theorem table_computableIn (A : Oracle) : ComputableIn {oracleFunction A} (table A) := by
  have hi : Primrec (fun u : List Bool => (u, 2 * u.length)) :=
    Primrec.id.pair (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
  exact RelativeComputable.comp
    (f := fun p : List Bool × ℕ => (List.range p.2).map (entry A p.1))
    (g := fun u : List Bool => (u, 2 * u.length))
    (RelativeComputable.tabulate (entry_computableIn A)) hi.computableIn

theorem table_eq_oraclePrefix {A S : Oracle} {u : List Bool} (hu : S ∈ cylinder u) :
    table A u = oraclePrefix (fun k => bit (join A S k)) (2 * u.length) := by
  apply List.map_congr_left
  intro k hk
  have hi : k / 2 < u.length := by
    have := List.mem_range.mp hk
    omega
  have hb := hu (k / 2) hi
  cases hk : k.bodd
  · simp [entry, join, hk]
  · simpa [entry, join, hk] using congrArg bit hb.symm

theorem mem_cylinder_take {S : Oracle} {u : List Bool} (hu : S ∈ cylinder u) (m : ℕ) :
    S ∈ cylinder (u.take m) := by
  intro i hi
  have him : i < m := by
    have := List.length_take_le m u
    omega
  have hiu : i < u.length := by
    have := List.length_take_le' m u
    omega
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt him] using hu i hiu

theorem take_eq_inputPrefix {S : Oracle} {u : List Bool} (hu : S ∈ cylinder u)
    {m : ℕ} (hm : m ≤ u.length) : u.take m = ScanRule.inputPrefix S m := by
  apply List.ext_getElem
  · simp [hm]
  · intro i hi hj
    have him : i < m := by simpa [hm] using hi
    rw [← List.getD_eq_getElem _ false hi, ← List.getD_eq_getElem _ false hj]
    have he : (u.take m).getD i false = u.getD i false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt him]
    rw [he, ScanRule.getD_inputPrefix S him]
    exact (hu i (him.trans_le hm)).symm

/-- Value completeness, rather than only domain completeness, for the compiled
ordinary program on finite oracle tables. -/
def Realizes (A S : Oracle) (f : List Bool → ℚ) (d : Nat.Partrec.Code) : Prop :=
  ∀ v, Approximates (Part.some (encode (f v))) (fun m =>
    d.eval (Nat.pair (encode (oraclePrefix (fun k => bit (join A S k)) m)) (encode v)))

theorem exists_code {A S : Oracle} {f : List Bool → ℚ}
    (hf : ComputableIn {oracleFunction (join A S)} f) :
    ∃ d : Nat.Partrec.Code, Realizes A S f d := by
  obtain ⟨c, hc⟩ := OracleCode.exists_code (RelativeComputable.total_decode_recursive hf)
  have hh : Partrec₂ (fun L : List ℕ => fun n => OracleCode.eval (lookup L) c n) :=
    OracleCode.eval_partrec lookup_partrec c
  obtain ⟨d, hd⟩ := partrec_code hh
  have hd' : ∀ L n, d.eval (Nat.pair (encode L) n) = OracleCode.eval (lookup L) c n :=
    fun L n => hd (L, n)
  refine ⟨d, fun v => ?_⟩
  simp only [hd']
  have ha := OracleCode.eval_approximates
    (prefix_approximates (fun k => bit (join A S k))) c (encode v)
  change Approximates (OracleCode.eval (oracleFunction (join A S)) c (encode v)) _ at ha
  simpa only [hc, RelativeComputable.decodeDefault_encode] using ha

/-- One bounded trial on one fixed source word. -/
def trial (A : Oracle) (d : Nat.Partrec.Code) (u v : List Bool) (t : ℕ) : Option ℚ :=
  (d.evaln t (Nat.pair (encode (table A u)) (encode v))).bind (decode (α := ℚ))

theorem trial_computableIn (A : Oracle) (d : Nat.Partrec.Code) :
    ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => trial A d p.1.1 p.1.2 p.2) := by
  have htable : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => table A p.1.1) :=
    RelativeComputable.comp (f := table A) (g := fun p : (List Bool × List Bool) × ℕ => p.1.1)
      (table_computableIn A) (Primrec.fst.comp Primrec.fst).computableIn
  have htableCode : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => encode (table A p.1.1)) :=
    RelativeComputable.comp (f := fun L : List ℕ => encode L)
      (g := fun p : (List Bool × List Bool) × ℕ => table A p.1.1)
      Primrec.encode.computableIn htable
  have hargument : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ =>
        Nat.pair (encode (table A p.1.1)) (encode p.1.2)) :=
    RelativeComputable.comp₂
      (f := Nat.pair)
      (g := fun p : (List Bool × List Bool) × ℕ => encode (table A p.1.1))
      (h := fun p : (List Bool × List Bool) × ℕ => encode p.1.2)
      Primrec₂.natPair.computableIn₂ htableCode
      (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hinput : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ =>
        ((p.2, d), Nat.pair (encode (table A p.1.1)) (encode p.1.2))) :=
    RelativeComputable.pair
      (Primrec.snd.pair (Primrec.const d)).computableIn
      hargument
  have heval : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ =>
        d.evaln p.2 (Nat.pair (encode (table A p.1.1)) (encode p.1.2))) :=
    RelativeComputable.comp
      (f := fun p : (ℕ × Nat.Partrec.Code) × ℕ => p.1.2.evaln p.1.1 p.2)
      (g := fun p : (List Bool × List Bool) × ℕ =>
        ((p.2, d), Nat.pair (encode (table A p.1.1)) (encode p.1.2)))
      Nat.Partrec.Code.primrec_evaln.computableIn hinput
  have hdecode : Primrec (fun p : Option ℕ => p.bind (decode (α := ℚ))) :=
    Primrec.option_bind₁ (Primrec.decode (α := ℚ))
  exact RelativeComputable.comp
    (f := fun p : Option ℕ => p.bind (decode (α := ℚ)))
    (g := fun p : (List Bool × List Bool) × ℕ =>
      d.evaln p.2 (Nat.pair (encode (table A p.1.1)) (encode p.1.2)))
    hdecode.computableIn heval

theorem trial_sound {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) {u v : List Bool} {t : ℕ} {q : ℚ}
    (hu : S ∈ cylinder u) (h : trial A d u v t = some q) : q = f v := by
  obtain ⟨a, ha, hq⟩ := Option.bind_eq_some_iff.mp h
  have he := Nat.Partrec.Code.evaln_sound ha
  rw [table_eq_oraclePrefix hu] at he
  have hv : a = encode (f v) := Part.mem_some_iff.mp ((hd v).1 _ a he)
  rw [hv, encodek] at hq
  exact (Option.some.inj hq).symm

theorem trial_mono (A : Oracle) (d : Nat.Partrec.Code) (u v : List Bool)
    {s t : ℕ} {q : ℚ} (hst : s ≤ t) (h : trial A d u v s = some q) :
    trial A d u v t = some q := by
  obtain ⟨a, ha, hq⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a, Nat.Partrec.Code.evaln_mono hst ha, hq⟩

/-- Every actual computation succeeds using one fixed finite source prefix. -/
theorem exists_trial {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) (v : List Bool) :
    ∃ M T, trial A d (ScanRule.inputPrefix S M) v T = some (f v) := by
  obtain ⟨M, hM⟩ := (hd v).2 (encode (f v)) (Part.mem_some _)
  have he := hM (2 * M) (by omega)
  obtain ⟨T, hT⟩ := Nat.Partrec.Code.evaln_complete.mp he
  refine ⟨M, T, ?_⟩
  have ht := table_eq_oraclePrefix (A := A) (ScanRule.mem_cylinder_inputPrefix S M)
  simp only [ScanRule.length_inputPrefix] at ht
  have hT' := Option.mem_def.mp hT
  simp only [trial, ht, hT', Option.bind_some, encodek]

/-- The first defined value in a finite list. -/
def first (L : List (Option ℚ)) : Option ℚ := L.findSome? id

theorem first_primrec : Primrec first :=
  (Primrec.list_head?.comp
    (Primrec.listFilterMap Primrec.id Primrec.snd.to₂)).of_eq
      fun _ => List.head?_filterMap

theorem mem_of_first_eq_some {L : List (Option ℚ)} {q : ℚ} (h : first L = some q) :
    some q ∈ L := by
  obtain ⟨p, hp, he⟩ := List.exists_of_findSome?_eq_some h
  change p = some q at he
  simpa only [he] using hp

theorem first_isSome_of_mem {L : List (Option ℚ)} {q : ℚ} (h : some q ∈ L) :
    (first L).isSome = true :=
  List.findSome?_isSome_iff.mpr ⟨some q, h, by simp⟩

/-- Search every available shorter source prefix at the supplied time bound.
Retaining shorter trials is essential for a uniform eventual time bound. -/
def approx (A : Oracle) (d : Nat.Partrec.Code) (u v : List Bool) (t : ℕ) : Option ℚ :=
  first ((List.range (u.length + 1)).map fun m => trial A d (u.take m) v t)

theorem approx_computableIn (A : Oracle) (d : Nat.Partrec.Code) :
    ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => approx A d p.1.1 p.1.2 p.2) := by
  have hi : Primrec (fun p : ((List Bool × List Bool) × ℕ) × ℕ =>
      ((p.1.1.1.take p.2, p.1.1.2), p.1.2)) :=
    ((Primrec.list_take.comp Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)
  have hr : ComputableIn₂ {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ => fun m => trial A d (p.1.1.take m) p.1.2 p.2) :=
    RelativeComputable.comp
      (f := fun p : (List Bool × List Bool) × ℕ => trial A d p.1.1 p.1.2 p.2)
      (g := fun p : ((List Bool × List Bool) × ℕ) × ℕ =>
        ((p.1.1.1.take p.2, p.1.1.2), p.1.2))
      (trial_computableIn A d) hi.computableIn
  have ht : ComputableIn {oracleFunction A}
      (fun p : ((List Bool × List Bool) × ℕ) × ℕ =>
        (List.range p.2).map fun m => trial A d (p.1.1.1.take m) p.1.1.2 p.1.2) :=
    RelativeComputable.tabulate
      (f := fun p : (List Bool × List Bool) × ℕ => fun m =>
        trial A d (p.1.1.take m) p.1.2 p.2) hr
  have hb : Primrec (fun p : (List Bool × List Bool) × ℕ =>
      (p, p.1.1.length + 1)) :=
    Primrec.id.pair (Primrec.succ.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
  have hl : ComputableIn {oracleFunction A}
      (fun p : (List Bool × List Bool) × ℕ =>
        (List.range (p.1.1.length + 1)).map fun m => trial A d (p.1.1.take m) p.1.2 p.2) :=
    RelativeComputable.comp
      (f := fun p : ((List Bool × List Bool) × ℕ) × ℕ =>
        (List.range p.2).map fun m => trial A d (p.1.1.1.take m) p.1.1.2 p.1.2)
      (g := fun p : (List Bool × List Bool) × ℕ => (p, p.1.1.length + 1))
      ht hb.computableIn
  exact RelativeComputable.comp (f := first)
    (g := fun p : (List Bool × List Bool) × ℕ =>
      (List.range (p.1.1.length + 1)).map fun m => trial A d (p.1.1.take m) p.1.2 p.2)
    first_primrec.computableIn hl

theorem approx_sound {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) {u v : List Bool} {t : ℕ} {q : ℚ}
    (hu : S ∈ cylinder u) (h : approx A d u v t = some q) : q = f v := by
  obtain ⟨m, _, hm⟩ := List.mem_map.mp (mem_of_first_eq_some h)
  exact trial_sound hd (mem_cylinder_take hu m) hm

/-- Any one successful shorter-prefix trial makes the complete search ready. -/
theorem approx_eq_some_of_trial {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) {u v : List Bool} {m t : ℕ} {q : ℚ}
    (hu : S ∈ cylinder u) (hm : m ≤ u.length)
    (h : trial A d (u.take m) v t = some q) : approx A d u v t = some q := by
  have hmem : some q ∈ (List.range (u.length + 1)).map
      (fun k => trial A d (u.take k) v t) :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), h⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (first_isSome_of_mem hmem)
  have hr' : approx A d u v t = some r := hr
  have he : r = q := (approx_sound hd hu hr').trans
    (trial_sound hd (mem_cylinder_take hu m) h).symm
  exact hr'.trans (congrArg some he)

/-- Completeness holds with separate fixed thresholds for source length and time. -/
theorem approx_complete {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) (v : List Bool) :
    ∃ M T, ∀ u, S ∈ cylinder u → M ≤ u.length →
      ∀ t, T ≤ t → approx A d u v t = some (f v) := by
  obtain ⟨M, T, h⟩ := exists_trial hd v
  refine ⟨M, T, fun u hu hm t ht => ?_⟩
  apply approx_eq_some_of_trial hd hu hm
  rw [take_eq_inputPrefix hu hm]
  exact trial_mono A d (ScanRule.inputPrefix S M) v ht h

/-- Along the actual source, a successful approximation persists under both
additional source information and a larger time bound. -/
theorem approx_persistent {A S : Oracle} {f : List Bool → ℚ} {d : Nat.Partrec.Code}
    (hd : Realizes A S f d) {u w v : List Bool} {s t : ℕ} {q : ℚ}
    (hu : S ∈ cylinder u) (hw : S ∈ cylinder w) (hlen : u.length ≤ w.length)
    (hst : s ≤ t) (h : approx A d u v s = some q) : approx A d w v t = some q := by
  obtain ⟨m, hm, htrial⟩ := List.mem_map.mp (mem_of_first_eq_some h)
  have hmu : m ≤ u.length := by have := List.mem_range.mp hm; omega
  have hmw := hmu.trans hlen
  have he : u.take m = w.take m :=
    (take_eq_inputPrefix hu hmu).trans (take_eq_inputPrefix hw hmw).symm
  rw [he] at htrial
  exact approx_eq_some_of_trial hd hw hmw (trial_mono A d (w.take m) v hst htrial)

end Klr.Computability.FiniteSource
