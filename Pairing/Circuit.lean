module

public import Pairing.WireSum
public import Pairing.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The spacetime directed graph for the difference of spin occupations -/

@[expose] public section
noncomputable section
open Classical Finset

namespace AH.Wire

abbrev Node (n : ℕ) (X : Type) := Coord n × X
abbrev Move (I : Type) := Dir I × Bool
abbrev Edge (n : ℕ) (X I W : Type) := (Node n X × Bool) ⊕ (Node n X × Move I) ⊕ W

structure Pins (n : ℕ) (X W : Type) where
  first : Coord n
  last : Coord n
  sep : first ≠ last
  sink : W → X
  source : W → X
  inj₁ : Function.Injective sink
  inj₂ : Function.Injective source

variable {n : ℕ} {X I W : Type}

abbrev vert (z : Node n X) (s : Bool) : Edge n X I W := .inl (z,s)
abbrev sideway (z : Node n X) (j : Move I) : Edge n X I W := .inr (.inl (z,j))
abbrev jumper (i : W) : Edge n X I W := .inr (.inr i)

structure Rays (n : ℕ) (X W : Type) where
  first : W → Coord n
  last : W → Coord n
  sink : W → X
  source : W → X

def Pins.rays (r : Pins n X W) : Rays n X W :=
  ⟨fun _ => r.first,fun _ => r.last,r.sink,r.source⟩

variable (r : Rays n X W)

def src : Edge n X I W → Node n X
  | .inl ((t,x),s) => if s then (t+1,x) else (t,x)
  | .inr (.inl (z,_)) => z
  | .inr (.inr i) => (r.first i,r.sink i)

def leave (z : Node n X) (s : Bool) : Edge n X I W :=
  vert (if s then (z.1-1,z.2) else z) s

def enter (z : Node n X) (s : Bool) : Edge n X I W :=
  vert (if s then z else (z.1-1,z.2)) s

theorem src_leave (z : Node n X) (s : Bool) : src r (leave (I := I) z s) = z := by
  cases s <;> simp [src,leave]

theorem leave_src (z : Node n X) (s : Bool) :
    leave (src r (vert (I := I) z s)) s = (vert z s : Edge n X I W) := by
  cases s <;> simp [src,leave]

variable [Fintype I]

def fanout (z : Node n X) : Finset (Edge n X I W) := univ.image (sideway z)

theorem side_mem (z : Node n X) (j : Move I) : sideway z j ∈ fanout (W := W) z :=
  mem_image_of_mem _ (mem_univ j)

theorem leave_not (z : Node n X) (s : Bool) :
    leave z s ∉ fanout (W := W) (I := I) z := by simp [leave,fanout]

omit [Fintype I] in
theorem side_inj (z : Node n X) : Function.Injective (sideway (I := I) (W := W) z) :=
  fun _ _ h => by simpa using h

omit [Fintype I] in
theorem jump_inj : Function.Injective (jumper (n := n) (I := I) (X := X) (W := W)) :=
  fun _ _ h => by simpa using h

variable [Fintype W]
def initialSet (n : ℕ) (X I W : Type) [Fintype W] : Finset (Edge n X I W) :=
  univ.image jumper

omit [Fintype I] in
theorem jump_mem (i : W) : jumper i ∈ initialSet n X I W := mem_image_of_mem _ (mem_univ _)

variable [AddCommGroup X] (δ : I → X)

def dst : Edge n X I W → Node n X
  | .inl ((t,x),s) => if s then (t,x) else (t+1,x)
  | .inr (.inl ((t,x),j)) => (t,near δ x j.1)
  | .inr (.inr i) => (r.last i,r.source i)

omit [Fintype W] [Fintype I] in
theorem dst_enter (z : Node n X) (s : Bool) : dst r δ (enter z s) = z := by
  cases s <;> simp [dst,enter]

omit [Fintype W] [Fintype I] in
theorem enter_dst (z : Node n X) (s : Bool) : enter (dst r δ (vert z s)) s = (vert z s : Edge n X I W) := by
  cases s <;> simp [dst,enter]

def choices (i : Edge n X I W) : Finset (Edge n X I W) :=
  let z := dst r δ i
  match i with
  | .inl (_,s) => insert (leave z s) (fanout z)
  | .inr _ => {leave z false,leave z true}

omit [Fintype W] in
theorem choice_src (i : Edge n X I W) (j : Edge n X I W) (h : j ∈ choices r δ i) :
    src r j = dst r δ i := by
  rcases i with ⟨z,s⟩|i
  · rcases mem_insert.mp h with e|e
    · rw [e,src_leave]
    obtain ⟨a,_,rfl⟩ := mem_image.mp e
    rfl
  rcases mem_insert.mp h with e|e
  · rw [e,src_leave]
  rw [mem_singleton.mp e,src_leave]

def net : Network (Edge n X I W) (Node n X) :=
  ⟨src r,dst r δ,choices r δ,choice_src r δ⟩

def cost (a b : ℝ) : Edge n X I W → ℝ
  | .inl _ => Real.exp (-a)
  | .inr (.inl _) => 4*b
  | .inr (.inr _) => 1

def factor : Edge n X I W → ℝ
  | .inl _ => 1
  | .inr _ => 2

end AH.Wire
