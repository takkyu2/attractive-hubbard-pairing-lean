module

public import Pairing.SparseSpin
import Mathlib.Tactic.Abel

/-! # Reading a finite interval of the periodic time coordinate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

structure Bin (n : ℕ) where
  start : Coord n
  len : ℕ
  cap : len ≤ side n

variable {n : ℕ} {J X C I : Type}

namespace Bin

variable (b : Bin n)

def cut (k : ℕ) := b.start + k
def slot (k : ℕ) := b.cut (k+1)
def indices := (range b.len).image b.slot

theorem pred (k : ℕ) : b.slot k - 1 = b.cut k := by
  rw [slot,cut,cut,Nat.cast_add,Nat.cast_one,← add_assoc,add_sub_cancel_right]

theorem slot_mem {k : ℕ} (hk : k < b.len) : b.slot k ∈ b.indices :=
  mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩

theorem injective {k j : ℕ} (hk : k < b.len) (hj : j < b.len) (he : b.slot k = b.slot j) :
    k = j := by
  have hh := congrArg (· - 1) he
  rw [pred,pred,cut,cut] at hh
  have hv := congrArg ZMod.val (add_left_cancel hh)
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (hk.trans_le b.cap),
    Nat.mod_eq_of_lt (hj.trans_le b.cap)] using hv

theorem size : b.indices.card = b.len := by
  rw [indices,card_image_of_injOn,card_range]
  exact fun _ hi _ hj => b.injective (mem_range.mp hi) (mem_range.mp hj)

def marks (R : Tape n J) (j : J) (k : ℕ) (v : Bool) := k < b.len ∧ R (b.slot k) = some (j,v)

variable (F : J → C) (c : C) (z : State J n) (s : Bool)

def line (k : ℕ) := layer s (z (b.cut k))

theorem constant_between {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ b.len)
    (h : ∀ k, l ≤ k → k < r → b.slot k ∉ jumps F c b.indices z s)
    {j : J} (hj : F j = c) :
    b.line z s l j = b.line z s r j := by
  induction r,hlr using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine (ih (by omega) (fun i h₁ h₂ => h i h₁ (by omega))).trans ?_
    have he : same F c s (z (b.slot k - 1)) (z (b.slot k)) :=
      of_not_not fun hm => h k hk (by omega) (mem_filter.mpr ⟨b.slot_mem (by omega),hm⟩)
    rw [pred] at he
    exact he j hj

variable {e : J ↪ X} [AddCommGroup X] {δ : I → X} {S : Finset (Coord n)} {R : Tape n J}

theorem reads (h : legal e δ S z R) (hs : b.indices ⊆ S) {j : J} {k : ℕ} {v : Bool}
    (hm : b.marks R j k v) :
    b.line z s k j = v ∧ b.line z s (k+1) j = v := by
  obtain ⟨ha,hb⟩ := (h _ (hs (b.slot_mem hm.1))).2 _ hm.2
  rw [pred] at ha
  exact ⟨by rw [line,ha]; exact layer_accepts hb s,layer_accepts hb s⟩

theorem no_read (h : legal e δ S z R) (hs : b.indices ⊆ S) {k : ℕ}
    (hk : b.slot k ∈ jumps F c b.indices z s) : R (b.slot k) = none := by
  obtain ⟨hk,hn⟩ := mem_filter.mp hk
  cases he : R (b.slot k) with
  | none => rfl
  | some p =>
    have hu := ((h _ (hs hk)).2 _ he).1
    exact (hn (fun j _ => by rw [hu])).elim

end Bin
end AH.Census.Group
