module

public import Klr.FillerExtraction
public import Mathlib.Data.List.Pairwise

/-!
# Finite source caches and their reserved filler coordinates

The list below is computed solely from a finite source transcript. A successful
check appends the physical coordinate immediately after the newest source bit.
Previously reserved coordinates keep their indices as the source cache grows;
all reserved coordinates are distinct and disjoint from every source query.
-/

@[expose] public section

namespace Klr.AdaptiveFillerCoordinates

open _root_.Klr.Computability
open AdaptiveRouter

variable (hit : ℕ → List Bool → Bool)

/-- The optional singleton reserved by the check after source index `n`. -/
def block (u : List Bool) (n : ℕ) : List ℕ :=
  if hit (levelAux hit u n) (u.take (n + 1)) then [n + levelAux hit u n + 1] else []

/-- Reserved filler coordinates, in the order determined by the finite source cache. -/
def coords (u : List Bool) : List ℕ :=
  ((List.range u.length).map (block hit u)).flatten

@[simp] theorem coords_nil : coords hit [] = [] := rfl

theorem block_append (u w : List Bool) {n : ℕ} (hn : n < u.length) :
    block hit (u ++ w) n = block hit u n := by
  rw [block, block, levelAux_append hit u w hn.le,
    List.take_append_of_le_length (by omega : n + 1 ≤ u.length)]

/-- Reading one source bit appends precisely its newly designated filler, if any. -/
theorem coords_append (u : List Bool) (b : Bool) :
    coords hit (u ++ [b]) = coords hit u ++
      (if hit (level hit u) (u ++ [b]) then
        [AdaptiveSource.cursor (mark hit) u + 1] else []) := by
  have hm : (List.range u.length).map (block hit (u ++ [b])) =
      (List.range u.length).map (block hit u) := by
    apply List.map_congr_left
    intro n hn
    exact block_append hit u [b] (List.mem_range.mp hn)
  have hb : block hit (u ++ [b]) u.length =
      if hit (level hit u) (u ++ [b]) then
        [AdaptiveSource.cursor (mark hit) u + 1] else [] := by
    rw [block, levelAux_append hit u [b] le_rfl, cursor_mark_eq]
    have ht : (u ++ [b]).take (u.length + 1) = u ++ [b] := by simp
    rw [ht]
    rfl
  simp only [coords, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hm, hb]

/-- Each reserved coordinate accounts for one counter advance. -/
@[simp] theorem length_coords (u : List Bool) : (coords hit u).length = level hit u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    rw [coords_append, List.length_append, level_append, mark_append, ih]
    cases hit (level hit u) (u ++ [b]) <;> simp [bit]

theorem coords_append_prefix (u w : List Bool) : coords hit u <+: coords hit (u ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, coords_append]
    exact ih.trans (List.prefix_append _ _)

/-- Later source information does not change any already reserved coordinate. -/
theorem coords_prefix {u w : List Bool} (h : u <+: w) : coords hit u <+: coords hit w := by
  obtain ⟨v, rfl⟩ := h
  exact coords_append_prefix hit u v

theorem coords_getD_prefix {u w : List Bool} (h : u <+: w) {k : ℕ}
    (hk : k < (coords hit u).length) (d : ℕ) :
    (coords hit w).getD k d = (coords hit u).getD k d := by
  obtain ⟨v, hv⟩ := coords_prefix hit h
  rw [← hv]
  exact List.getD_append _ _ _ _ hk

/-- A successful optional lookup remains the same after extending the source cache. -/
theorem coords_getElem?_prefix {u w : List Bool} (h : u <+: w) {k p : ℕ}
    (hk : (coords hit u)[k]? = some p) : (coords hit w)[k]? = some p := by
  have hlen : k < (coords hit u).length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨v, hv⟩ := coords_prefix hit h
  rw [← hv, List.getElem?_append_left hlen]
  exact hk

/-- Every reserved coordinate is behind the next source query. -/
theorem lt_cursor_of_mem (u : List Bool) {p : ℕ} (hp : p ∈ coords hit u) :
    p < AdaptiveSource.cursor (mark hit) u := by
  induction u using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton u b ih =>
    rw [coords_append] at hp
    rw [AdaptiveSource.cursor_append, mark_append]
    cases hh : hit (level hit u) (u ++ [b]) with
    | false =>
      simp only [hh, Bool.false_eq_true, ite_false, List.append_nil] at hp
      have h := ih hp
      simp only [bit_false]
      omega
    | true =>
      simp only [hh, ite_true, List.mem_append, List.mem_singleton] at hp
      simp only [bit_true]
      rcases hp with hp | rfl
      · have h := ih hp
        omega
      · omega

/-- Source queries of an extension cannot consume a reserved coordinate. -/
theorem ne_cursor_append_of_mem (u w : List Bool) {p : ℕ} (hp : p ∈ coords hit u) :
    p ≠ AdaptiveSource.cursor (mark hit) (u ++ w) := by
  have hp' := lt_cursor_of_mem hit u hp
  have h := (AdaptiveSource.cursor_append_bounds (mark hit) u w).1
  omega

theorem cursor_take_le (u : List Bool) (i : ℕ) :
    AdaptiveSource.cursor (mark hit) (u.take i) ≤ AdaptiveSource.cursor (mark hit) u := by
  have h := (AdaptiveSource.cursor_append_bounds (mark hit) (u.take i) (u.drop i)).1
  rw [List.take_append_drop] at h
  omega

/-- Reserved coordinates are disjoint from all past and present source queries. -/
theorem ne_source_prefix_of_mem (u : List Bool) {p : ℕ} (hp : p ∈ coords hit u) (i : ℕ) :
    p ≠ AdaptiveSource.cursor (mark hit) (u.take i) := by
  induction u using List.reverseRecOn generalizing p i with
  | nil => simp at hp
  | append_singleton u b ih =>
    by_cases hi : i ≤ u.length
    · rw [List.take_append_of_le_length hi]
      rw [coords_append] at hp
      cases hh : hit (level hit u) (u ++ [b]) with
      | false =>
        simp only [hh, Bool.false_eq_true, ite_false, List.append_nil] at hp
        exact ih hp i
      | true =>
        simp only [hh, ite_true, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ih hp i
        · have h := cursor_take_le hit u i
          omega
    · have ht : (u ++ [b]).take i = u ++ [b] :=
        List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
      rw [ht]
      exact Nat.ne_of_lt (lt_cursor_of_mem hit (u ++ [b]) hp)

/-- The finite list is strictly increasing, hence contains no repeated coordinates. -/
theorem pairwise_coords (u : List Bool) : (coords hit u).Pairwise (· < ·) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [coords_append]
    cases hh : hit (level hit u) (u ++ [b]) with
    | false => simpa only [hh, Bool.false_eq_true, ite_false, List.append_nil] using ih
    | true =>
      simp only [ite_true, List.pairwise_append, List.pairwise_singleton,
        List.mem_singleton, forall_eq]
      exact ⟨ih, trivial, fun p hp => (lt_cursor_of_mem hit u hp).trans (Nat.lt_succ_self _)⟩

theorem nodup_coords (u : List Bool) : (coords hit u).Nodup :=
  (pairwise_coords hit u).imp fun h => Nat.ne_of_lt h

/-- Equal successful coordinate lookups have the same filler index. -/
theorem coords_getElem?_inj (u : List Bool) {i j p : ℕ}
    (hi : (coords hit u)[i]? = some p) (hj : (coords hit u)[j]? = some p) : i = j :=
  (nodup_coords hit u).eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp hi).1
    (hi.trans hj.symm)

/-- The finite coordinate table is computable using the same routing oracle. -/
theorem coords_computableIn {A : Oracle}
    (hh : ComputableIn₂ {oracleFunction A} hit) :
    ComputableIn {oracleFunction A} (coords hit) := by
  have hj : ComputableIn₂ {oracleFunction A} (levelAux hit) := levelAux_computableIn hit hh
  have hp : Primrec (fun p : List Bool × ℕ => p.1.take (p.2 + 1)) :=
    Primrec.list_take.comp (Primrec.succ.comp Primrec.snd) Primrec.fst
  have hb := RelativeComputable.comp₂ (f := hit)
    (g := fun p : List Bool × ℕ => levelAux hit p.1 p.2)
    (h := fun p : List Bool × ℕ => p.1.take (p.2 + 1)) hh hj hp.computableIn
  have hn : ComputableIn {oracleFunction A} (fun p : List Bool × ℕ =>
      p.2 + levelAux hit p.1 p.2 + 1) :=
    RelativeComputable.comp (f := Nat.succ)
      (g := fun p : List Bool × ℕ => p.2 + levelAux hit p.1 p.2) Primrec.succ.computableIn
      (RelativeComputable.comp₂ (f := Nat.add)
        (g := fun p : List Bool × ℕ => p.2)
        (h := fun p : List Bool × ℕ => levelAux hit p.1 p.2)
        Primrec.nat_add.computableIn₂ ComputableIn.snd hj)
  have hc : Primrec (fun p : Bool × ℕ => if p.1 then [p.2] else []) :=
    (Primrec.cond Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])).of_eq
        (fun p => by cases p.1 <;> rfl)
  have hblock : ComputableIn₂ {oracleFunction A} (block hit) :=
    RelativeComputable.comp (f := fun p : Bool × ℕ => if p.1 then [p.2] else [])
      (g := fun p : List Bool × ℕ =>
        (hit (levelAux hit p.1 p.2) (p.1.take (p.2 + 1)), p.2 + levelAux hit p.1 p.2 + 1))
      hc.computableIn (RelativeComputable.pair hb hn)
  have ht := RelativeComputable.comp
    (f := fun p : List Bool × ℕ => (List.range p.2).map (block hit p.1))
    (g := fun u : List Bool => (u, u.length)) (RelativeComputable.tabulate hblock)
    (Primrec.id.pair Primrec.list_length).computableIn
  exact RelativeComputable.comp (f := List.flatten)
    (g := fun u : List Bool => (List.range u.length).map (block hit u))
    Primrec.list_flatten.computableIn ht

/-- For the actual source, every already reserved table entry is the canonical
filler coordinate with the same index. -/
theorem getD_coords_sourcePrefix {A : Oracle} (U : UniversalMartinLofTestRelative A)
    {R : Cantor} (hR : ¬MartinLofRandomRelative A R) (n k : ℕ)
    (hk : k < (coords U.hit (ScanRule.inputPrefix (U.source R) n)).length) (d : ℕ) :
    (coords U.hit (ScanRule.inputPrefix (U.source R) n)).getD k d = U.fillerPosition hR k := by
  induction n generalizing k with
  | zero =>
    change k < 0 at hk
    omega
  | succ n ih =>
    rw [inputPrefix_succ, coords_append] at hk ⊢
    cases hh : U.hit (level U.hit (ScanRule.inputPrefix (U.source R) n))
        (ScanRule.inputPrefix (U.source R) n ++ [U.source R n]) with
    | false =>
      simp only [hh, Bool.false_eq_true, ite_false, List.append_nil] at hk ⊢
      exact ih k hk
    | true =>
      simp only [hh, ite_true] at hk ⊢
      by_cases hkn : k < (coords U.hit (ScanRule.inputPrefix (U.source R) n)).length
      · rw [List.getD_append _ _ _ _ hkn]
        exact ih k hkn
      · have hke : k = (coords U.hit (ScanRule.inputPrefix (U.source R) n)).length := by
          simp only [List.length_append, List.length_singleton] at hk
          omega
        have hlevel : AdaptiveRouter.counter U.hit (U.source R) n = k := by
          rw [hke, length_coords]
          rfl
        have hhit : U.hit (AdaptiveRouter.counter U.hit (U.source R) n)
            (ScanRule.inputPrefix (U.source R) (n + 1)) = true := by
          simpa only [counter, inputPrefix_succ] using hh
        have htime := U.fillerTime_eq_of_hit hR hlevel hhit
        have hsub : k - (coords U.hit (ScanRule.inputPrefix (U.source R) n)).length = 0 := by omega
        rw [List.getD_append_right _ _ _ _ (by omega), hsub]
        simp only [List.getD_cons_zero]
        rw [UniversalMartinLofTestRelative.fillerPosition, htime,
          UniversalMartinLofTestRelative.sourcePosition, cursor_mark_eq]
        simp only [ScanRule.length_inputPrefix, counter]

/-- Optional lookups in the finite table have the same canonical interpretation. -/
theorem getElem?_coords_sourcePrefix {A : Oracle} (U : UniversalMartinLofTestRelative A)
    {R : Cantor} (hR : ¬MartinLofRandomRelative A R) (n k : ℕ)
    (hk : k < (coords U.hit (ScanRule.inputPrefix (U.source R) n)).length) :
    (coords U.hit (ScanRule.inputPrefix (U.source R) n))[k]? = some (U.fillerPosition hR k) := by
  rw [List.getElem?_eq_getElem hk]
  congr 1
  rw [← List.getD_eq_getElem _ 0 hk]
  exact getD_coords_sourcePrefix U hR n k hk 0

end Klr.AdaptiveFillerCoordinates
