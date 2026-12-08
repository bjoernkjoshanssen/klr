module

public import Klr.Computability.RelativeComputable
public import Mathlib.Data.List.Range

/-!
# The first defined value in a finite numerical list

If one candidate succeeds and all earlier successful candidates agree with it,
the first success is unchanged by appending any further candidates. This lets
finite-prefix simulations retain a short sound computation while later,
longer oracle approximations may still be inaccurate.
-/

@[expose] public section

namespace Klr.Computability.FiniteFirst

def first (L : List (Option ℕ)) : Option ℕ := L.findSome? id

theorem first_primrec : Primrec first :=
  (Primrec.list_head?.comp
    (Primrec.listFilterMap Primrec.id Primrec.snd.to₂)).of_eq
      fun _ => List.head?_filterMap

theorem mem_of_first_eq_some {L : List (Option ℕ)} {v : ℕ}
    (h : first L = some v) : some v ∈ L := by
  obtain ⟨p, hp, he⟩ := List.exists_of_findSome?_eq_some h
  change p = some v at he
  simpa only [he] using hp

theorem first_isSome_of_mem {L : List (Option ℕ)} {v : ℕ}
    (h : some v ∈ L) : (first L).isSome = true :=
  List.findSome?_isSome_iff.mpr ⟨some v, h, by simp⟩

/-- A successful candidate whose earlier defined values are sound determines
the first defined result, regardless of all later candidates. -/
theorem first_range_eq_some {q : ℕ → Option ℕ} {v j s : ℕ}
    (hjs : j ≤ s) (hj : q j = some v)
    (hsound : ∀ k, k ≤ j → ∀ w, q k = some w → w = v) :
    first ((List.range (s + 1)).map q) = some v := by
  have hmem : some v ∈ (List.range (j + 1)).map q :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_self j), hj⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (first_isSome_of_mem hmem)
  have hw' : first ((List.range (j + 1)).map q) = some w := Option.mem_def.mp hw
  obtain ⟨k, hk, hkw⟩ := List.mem_map.mp (mem_of_first_eq_some hw')
  have hwv : w = v := hsound k (Nat.lt_succ_iff.mp (List.mem_range.mp hk)) w hkw
  have hsmall : first ((List.range (j + 1)).map q) = some v :=
    hw'.trans (congrArg some hwv)
  have hp : List.range (j + 1) <+: List.range (s + 1) := by
    simpa only [List.take_range, Nat.min_eq_left (Nat.succ_le_succ hjs)] using
      List.take_prefix (j + 1) (List.range (s + 1))
  exact (hp.map q).findSome?_eq_some hsmall

end Klr.Computability.FiniteFirst
