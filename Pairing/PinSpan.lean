module

public import Pairing.PinKernel
public import Pairing.Tile

/-! # Absolute row and column positions on a pin-to-pin interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock

structure Span (n : ℕ) (X : Type) where
  site : X
  lo : Fin (n+1)
  hi : Fin (n+1)
  lt : lo < hi

namespace Span

variable {n : ℕ} {X : Type} (s : Span n X)

def len := s.hi.val - s.lo.val - 1
abbrev Idx := Fin (s.len+1)

theorem size : s.lo.val+1+s.len = s.hi.val := by
  have := s.lt
  unfold len
  omega

def time (i : s.Idx) : Fin (n+1) :=
  ⟨s.lo.val+1+i.val,by have := s.size; omega⟩

def pos (i : s.Idx) : Grid n X := (s.time i,s.site)
def left : Grid n X := (s.lo,s.site)
def right : Grid n X := (s.hi,s.site)

theorem loc (i : s.Idx) : s.lo < s.time i ∧ s.time i ≤ s.hi := by
  have := s.size
  simp only [time,Fin.lt_def,Fin.le_def]
  omega

theorem between (i : Fin s.len) : s.lo < s.time i.castSucc ∧ s.time i.castSucc < s.hi := by
  have := s.size
  simp only [time,Fin.lt_def,Fin.val_castSucc]
  omega

theorem inj : Function.Injective s.time :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem strict : StrictMono s.time :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem pos_inj : Function.Injective s.pos :=
  fun _ _ h => s.inj (congrArg Prod.fst h)

@[simp] theorem pos_last : s.pos (Fin.last s.len) = s.right := by
  exact Prod.ext (Fin.ext s.size) rfl

theorem left_ne (j : s.Idx) : s.left ≠ s.pos j :=
  fun h => (s.loc j).1.ne (congrArg Prod.fst h)

theorem pos_iff (u : Fin (n+1)) :
    (∃ i, s.time i = u) ↔ s.lo < u ∧ u ≤ s.hi := by
  constructor
  · rintro ⟨i,rfl⟩
    exact s.loc i
  intro h
  have := s.size
  refine ⟨⟨u.val - (s.lo.val+1),by omega⟩,Fin.ext ?_⟩
  simp only [time]
  omega

theorem active_iff (u : Fin (n+1)) :
    (∃ i : Fin s.len, s.time i.castSucc = u) ↔ s.lo < u ∧ u < s.hi := by
  constructor
  · rintro ⟨i,rfl⟩
    exact s.between i
  intro h
  have := s.size
  refine ⟨⟨u.val - (s.lo.val+1),by omega⟩,Fin.ext ?_⟩
  simp only [time,Fin.val_castSucc]
  omega

structure BoundedBy (R : Pins n X) (p q : Bool) : Prop where
  first : atPin R s.lo s.site p
  last : atPin R s.hi s.site q
  middle : ∀ t, s.lo < t → t < s.hi → uncut R t s.site

end Span
end AH.Wick.Clock
