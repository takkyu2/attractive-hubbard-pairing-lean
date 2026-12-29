module

public import Pairing.FieldString
import Mathlib.Tactic.Linarith

/-! # The two end strings and the optional midpoint fields -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]


variable {l q : ℕ}

def noneAt (α : Type) : Fin 0 → α := Fin.elim0

def blank : Fin 0 → Single X := noneAt _

theorem sorted_empty (m : ℕ) : StrictMono (noneAt (Fin m)) :=
  fun i => Fin.elim0 i

theorem blank_fields :
    Fields (blank (X := X)) (noneAt _) (noneAt _) (noneAt _) (noneAt _) :=
  ⟨sorted_empty _,sorted_empty _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩

def pivot (x y : X) : Fin 2 → Single X := ![(f x)ᵀ,f y]

theorem pivot_product (x y : X) : ordered (pivot x y) = transfer x y := by
  simp [pivot,ordered,transfer,List.ofFn_succ]

theorem pivot_fields (x y : X) :
    Fields (pivot x y) (fun _ : Fin 1 => 0) (fun _ => x) (fun _ : Fin 1 => 1) (fun _ => y) := by
  refine ⟨fun i j h => by omega,fun i j h => by omega,fun _ _ => by decide,
    fun _ => rfl,fun _ => rfl,?_⟩
  intro j h h'
  have := h 0
  have := h' 0
  omega

theorem raised_fields (x : Fin k → X) : Fields (raised x) id x (noneAt _) (noneAt _) :=
  ⟨strictMono_id,sorted_empty _,fun _ i => Fin.elim0 i,fun _ => rfl,fun i => Fin.elim0 i,
    fun i hi _ => (hi i rfl).elim⟩

theorem lowered_fields (y : Fin k → X) :
    Fields (lowered y) (noneAt _) (noneAt _) id (y ∘ Fin.rev) :=
  ⟨sorted_empty _,strictMono_id,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => rfl,
    fun i _ hi => (hi i rfl).elim⟩

theorem Fields.pad {F : Fin n → Single X} {u : Fin k → Fin n} {x : Fin k → X}
    {v : Fin l → Fin n} {y : Fin l → X} (h : Fields F u x v y) (a : ℕ) :
    Fields (spanTime a F) (Fin.natAdd a ∘ u) x (Fin.natAdd a ∘ v) y := by
  have hr : StrictMono (Fin.natAdd a : Fin n → Fin (a+n)) := fun _ _ hi => Nat.add_lt_add_left hi _
  refine ⟨hr.comp h.up,hr.comp h.down,fun i j => hr.injective.ne (h.apart i j),
    fun i => (Fin.append_right ..).trans (h.create i),
    fun j => (Fin.append_right ..).trans (h.destroy j),?_⟩
  intro t
  refine Fin.addCases (fun i _ _ => Fin.append_left ..) (fun i hi hj => ?_) t
  rw [spanTime,Fin.append_right]
  exact h.rest _ (fun j e => hi j (congrArg (Fin.natAdd a) e)) (fun j e => hj j (congrArg (Fin.natAdd a) e))

theorem Fields.equalize {F : Fin n → Single X} {u : Fin k → Fin n} {x : Fin k → X}
    {v : Fin l → Fin n} {y : Fin l → X} (h : Fields F u x v y) (he : k = l) :
    Fields F u x (v ∘ Fin.cast he) (y ∘ Fin.cast he) := by
  subst l
  exact h

theorem Fields.otherwise {F : Fin n → Single X} {u : Fin k → Fin n} {x : Fin k → X}
    {v : Fin l → Fin n} {y : Fin l → X} (h : Fields F u x v y) :
    ∀ i ∉ slots u ∪ slots v, F i = 1 := by
  intro i hi
  exact h.rest i (fun j e => hi (e.symm ▸ mem_union_left _ (slot_mem u j)))
    (fun j e => hi (e.symm ▸ mem_union_right _ (slot_mem v j)))

end AH.Sweep
