module

public import Klr.AdaptiveFillerCoordinates

/-!
# A total scheduler for source queries and delayed filler wagers

The state records the source answers read so far and the filler answers already
wagered on. A ready wager uses the next reserved filler coordinate; otherwise
one fresh source bit is read. This module proves totality and freshness for
every raw answer transcript, independently of the behavior of the wager
approximation. Computability, capital, and progress on the intended input are
proved separately.
-/

@[expose] public section

namespace Klr.FillerScheduler

open AdaptiveFillerCoordinates AdaptiveRouter

/-- Source answers and previously wagered filler answers. -/
abbrev State := List Bool × List Bool

variable (hit : ℕ → List Bool → Bool)
  (approx : List Bool → List Bool → ℕ → Option ℚ)

/-- A wager is ready only when its target coordinate and rational stake are both available. -/
def plan (s : State) : Option (ℕ × ℚ) := do
  let p ← (coords hit s.1)[s.2.length]?
  let w ← approx s.1 s.2 s.1.length
  pure (p, w)

/-- The next physical query is a reserved filler or the next fresh source coordinate. -/
def query (s : State) : ℕ :=
  match plan hit approx s with
  | none => AdaptiveSource.cursor (mark hit) s.1
  | some a => a.1

/-- Reading a source bit extends the source cache; placing a wager extends the filler cache. -/
def advance (s : State) (b : Bool) : State :=
  match plan hit approx s with
  | none => (s.1 ++ [b], s.2)
  | some _ => (s.1, s.2 ++ [b])

def initial : State := ([], [])

/-- State obtained after replaying a raw physical answer transcript. -/
def state (v : List Bool) : State := v.foldl (advance hit approx) initial

theorem plan_spec (s : State) (p : ℕ) (w : ℚ) :
    plan hit approx s = some (p, w) ↔
      (coords hit s.1)[s.2.length]? = some p ∧
        approx s.1 s.2 s.1.length = some w := by
  cases hp : (coords hit s.1)[s.2.length]? <;>
    cases hw : approx s.1 s.2 s.1.length <;> simp [plan, hp, hw]

@[simp] theorem state_nil : state hit approx [] = initial := rfl

theorem state_snoc (v : List Bool) (b : Bool) :
    state hit approx (v ++ [b]) = advance hit approx (state hit approx v) b := by
  simp [state]

/-- All filler answers correspond to coordinates already reserved by the source. -/
def Valid (s : State) : Prop := s.2.length ≤ (coords hit s.1).length

theorem valid_initial : Valid hit initial := by simp [Valid, initial]

theorem valid_advance (s : State) (hs : Valid hit s) (b : Bool) :
    Valid hit (advance hit approx s b) := by
  cases hp : plan hit approx s with
  | none =>
    rw [Valid, advance, hp]
    exact hs.trans (coords_append_prefix hit s.1 [b]).length_le
  | some a =>
    have hlookup := ((plan_spec hit approx s a.1 a.2).mp hp).1
    have hlt := (List.getElem?_eq_some_iff.mp hlookup).1
    simpa only [Valid, advance, hp, List.length_append, List.length_singleton] using
      Nat.succ_le_of_lt hlt

theorem valid_state (v : List Bool) : Valid hit (state hit approx v) := by
  induction v using List.reverseRecOn with
  | nil => exact valid_initial hit
  | append_singleton v b ih => rw [state_snoc]; exact valid_advance hit approx _ ih b

theorem lengths_advance (s : State) (b : Bool) :
    (advance hit approx s b).1.length + (advance hit approx s b).2.length =
      s.1.length + s.2.length + 1 := by
  cases hp : plan hit approx s <;>
    simp only [advance, hp, List.length_append, List.length_singleton] <;> omega

/-- Every physical answer is recorded in exactly one of the two caches. -/
theorem lengths_state (v : List Bool) :
    (state hit approx v).1.length + (state hit approx v).2.length = v.length := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [state_snoc, lengths_advance, ih, List.length_append, List.length_singleton]

theorem state_length (v : List Bool) :
    (state hit approx v).1.length + (state hit approx v).2.length = v.length :=
  lengths_state hit approx v

theorem advance_filler_length_bounds (s : State) (b : Bool) :
    s.2.length ≤ (advance hit approx s b).2.length ∧
      (advance hit approx s b).2.length ≤ s.2.length + 1 := by
  cases hp : plan hit approx s <;> simp [advance, hp]

theorem advance_source_length_bounds (s : State) (b : Bool) :
    s.1.length ≤ (advance hit approx s b).1.length ∧
      (advance hit approx s b).1.length ≤ s.1.length + 1 := by
  cases hp : plan hit approx s <;> simp [advance, hp]

theorem source_prefix_advance (s : State) (b : Bool) : s.1 <+: (advance hit approx s b).1 := by
  cases hp : plan hit approx s <;> simp [advance, hp]

theorem filler_prefix_advance (s : State) (b : Bool) : s.2 <+: (advance hit approx s b).2 := by
  cases hp : plan hit approx s <;> simp [advance, hp]

theorem source_prefix_state_append (v w : List Bool) :
    (state hit approx v).1 <+: (state hit approx (v ++ w)).1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, state_snoc]
    exact ih.trans (source_prefix_advance hit approx _ b)

theorem filler_prefix_state_append (v w : List Bool) :
    (state hit approx v).2 <+: (state hit approx (v ++ w)).2 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, state_snoc]
    exact ih.trans (filler_prefix_advance hit approx _ b)

theorem source_prefix_state {v w : List Bool} (h : v <+: w) :
    (state hit approx v).1 <+: (state hit approx w).1 := by
  obtain ⟨t, rfl⟩ := h
  exact source_prefix_state_append hit approx v t

theorem filler_prefix_state {v w : List Bool} (h : v <+: w) :
    (state hit approx v).2 <+: (state hit approx w).2 := by
  obtain ⟨t, rfl⟩ := h
  exact filler_prefix_state_append hit approx v t

/-- Physical coordinates whose answers have already been recorded. -/
def Used (s : State) (p : ℕ) : Prop :=
  (∃ i < s.1.length, p = AdaptiveSource.cursor (mark hit) (s.1.take i)) ∨
    p ∈ (coords hit s.1).take s.2.length

/-- Extending either cache preserves all previously recorded coordinates. -/
theorem used_advance (s : State) (hs : Valid hit s) (b : Bool) {p : ℕ}
    (hp : Used hit s p) : Used hit (advance hit approx s b) p := by
  cases hplan : plan hit approx s with
  | none =>
    rw [advance, hplan]
    rcases hp with ⟨i, hi, he⟩ | hp
    · left
      refine ⟨i, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      simpa only [List.take_append_of_le_length hi.le] using he
    · right
      obtain ⟨t, ht⟩ := coords_append_prefix hit s.1 [b]
      change p ∈ (coords hit (s.1 ++ [b])).take s.2.length
      rw [← ht, List.take_append_of_le_length hs]
      exact hp
  | some a =>
    rw [advance, hplan]
    rcases hp with hp | hp
    · exact Or.inl hp
    · right
      simp only [List.length_append, List.length_singleton]
      exact List.take_subset_take_left _ (Nat.le_succ _) hp

/-- The newly queried coordinate is recorded after its answer arrives. -/
theorem query_used_advance (s : State) (b : Bool) :
    Used hit (advance hit approx s b) (query hit approx s) := by
  cases hp : plan hit approx s with
  | none =>
    rw [advance, query, hp]
    left
    refine ⟨s.1.length, by simp, ?_⟩
    simp
  | some a =>
    rw [advance, query, hp]
    right
    have hlookup := ((plan_spec hit approx s a.1 a.2).mp hp).1
    apply List.mem_iff_getElem?.mpr
    refine ⟨s.2.length, ?_⟩
    simpa only [List.length_append, List.length_singleton, List.getElem?_take_of_succ] using hlookup

private theorem not_mem_take_of_lookup {L : List ℕ} (hL : L.Pairwise (· < ·))
    {i p : ℕ} (hi : L[i]? = some p) : p ∉ L.take i := by
  intro hp
  have hd : p ∈ L.drop i := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨0, by simpa only [List.getElem?_drop, Nat.add_zero] using hi⟩
  exact Nat.lt_irrefl p (hL.rel_of_mem_take_of_mem_drop hp hd)

/-- Every planned query is fresh, even if the approximation diverges forever. -/
theorem query_not_used (s : State) : ¬Used hit s (query hit approx s) := by
  cases hp : plan hit approx s with
  | none =>
    rw [query, hp]
    dsimp only
    rintro (⟨i, hi, he⟩ | hmem)
    · have hlt := AdaptiveSource.cursor_take_lt (mark hit) s.1 hi
      omega
    · have hlt := lt_cursor_of_mem hit s.1 (List.take_subset _ _ hmem)
      omega
  | some a =>
    rw [query, hp]
    dsimp only
    have hlookup := ((plan_spec hit approx s a.1 a.2).mp hp).1
    have hmem : a.1 ∈ coords hit s.1 := List.mem_iff_getElem?.mpr ⟨_, hlookup⟩
    rintro (⟨i, _, he⟩ | hpast)
    · exact ne_source_prefix_of_mem hit s.1 hmem i he
    · exact not_mem_take_of_lookup (pairwise_coords hit s.1) hlookup hpast

theorem used_state_append (v w : List Bool) {p : ℕ} (hp : Used hit (state hit approx v) p) :
    Used hit (state hit approx (v ++ w)) p := by
  induction w using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton w b ih =>
    rw [← List.append_assoc, state_snoc]
    exact used_advance hit approx _ (valid_state hit approx _) b ih

theorem used_state_prefix {v w : List Bool} (h : v <+: w) {p : ℕ}
    (hp : Used hit (state hit approx v) p) : Used hit (state hit approx w) p := by
  obtain ⟨t, rfl⟩ := h
  exact used_state_append hit approx v t hp

theorem previous_query_used (v : List Bool) {n : ℕ} (hn : n < v.length) :
    Used hit (state hit approx v) (query hit approx (state hit approx (v.take n))) := by
  have hstep := query_used_advance hit approx (state hit approx (v.take n)) v[n]
  have hused : Used hit (state hit approx (v.take (n + 1)))
      (query hit approx (state hit approx (v.take n))) := by
    rw [← List.take_concat_get' v n hn, state_snoc]
    exact hstep
  exact used_state_prefix hit approx (List.take_prefix (n + 1) v) hused

/-- Raw answer transcripts always induce a legal total nonmonotone scan. -/
theorem fresh (v : List Bool) (n : ℕ) (hn : n < v.length) :
    query hit approx (state hit approx (v.take n)) ≠ query hit approx (state hit approx v) := by
  intro he
  have hu := previous_query_used hit approx v hn
  rw [he] at hu
  exact query_not_used hit approx _ hu

end Klr.FillerScheduler
