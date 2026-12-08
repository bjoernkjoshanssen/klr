module

public import Klr.Computability.RelativeComputable

/-!
# Finite Boolean quantifiers and numerical bounds with an oracle
-/

@[expose] public section

namespace Klr.Computability.RelativeComputable

variable {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α] [Inhabited α]

theorem any_lt {r : α → ℕ → Bool} (hr : ComputableIn₂ O r) :
    ComputableIn₂ O (fun a n => (List.range n).any (r a)) := by
  have hb : Primrec (fun L : List Bool => L.any id) :=
    Primrec.list_any Primrec.id Primrec.snd.to₂
  have h := comp (f := fun L : List Bool => L.any id)
    (g := fun p : α × ℕ => (List.range p.2).map (r p.1))
    hb.computableIn (tabulate hr)
  apply of_eq h
  intro p
  simp only [List.any_map, Function.comp_def, id_eq]

theorem all_lt {r : α → ℕ → Bool} (hr : ComputableIn₂ O r) :
    ComputableIn₂ O (fun a n => (List.range n).all (r a)) := by
  have hb : Primrec (fun L : List Bool => L.all id) :=
    Primrec.list_all Primrec.id Primrec.snd.to₂
  have h := comp (f := fun L : List Bool => L.all id)
    (g := fun p : α × ℕ => (List.range p.2).map (r p.1))
    hb.computableIn (tabulate hr)
  apply of_eq h
  intro p
  simp only [List.all_map, Function.comp_def, id_eq]

/-- Summing a finite initial segment gives a computable bound on each entry. -/
def prefixSum (g : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map g).sum

theorem prefixSum_computableIn {g : ℕ → ℕ} (hg : ComputableIn O g) :
    ComputableIn O (prefixSum g) := by
  have hr : ComputableIn₂ O (fun (_ : ℕ) k => g k) :=
    comp (f := g) (g := fun p : ℕ × ℕ => p.2) hg ComputableIn.snd
  have hl : ComputableIn O (fun n => (List.range n).map g) :=
    comp (f := fun p : ℕ × ℕ => (List.range p.2).map g)
      (g := fun n : ℕ => (n, n)) (tabulate hr) (Primrec.id.pair Primrec.id).computableIn
  exact comp (f := List.sum) (g := fun n => (List.range n).map g)
    (Primrec.list_sum Primrec.id).computableIn hl

theorem le_prefixSum (g : ℕ → ℕ) {i n : ℕ} (hi : i < n) : g i ≤ prefixSum g n :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

end Klr.Computability.RelativeComputable
