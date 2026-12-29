module

public import Pairing.BgFrame
public import Pairing.EndsCross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unused early and late sockets and the sole possible physical cut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

structure Socket (I Y σ : Type) where
  early : I → σ
  late : Y → σ
  gain : Bool → σ
  loss : Bool → σ

theorem singly.unique (hw : singly w) (hi : w i ≠ none) (hj : w j ≠ none) : i = j := by
  rcases hw with rfl|⟨a,z,rfl⟩
  · exact (hi rfl).elim
  have left : a = i := of_not_not fun he => hi (ite_eq_right he)
  have right : a = j := of_not_not fun he => hj (ite_eq_right he)
  exact left.symm.trans right

namespace Socket
variable (A : Socket I Y σ)

def needed (l : I → Pick Y) (S : Finset I) (i : I) :=
  i ∉ S ∨ (l i).s ≠ none

def up (l : I → Pick Y) (S : Finset I) (i : I) :=
  if i ∈ S then A.gain ((l i).s.getD false) else A.late (l i).y

def down (l : I → Pick Y) (S : Finset I) (i : I) :=
  if i ∈ S then A.loss ((l i).s.getD false) else A.early i

def links [Fintype I] (l : I → Pick Y) (S : Finset I) : Ends σ where
  idx := {i // needed l S i}
  row z := A.up l S z.val
  col z := A.down l S z.val

theorem uses (hi : i ∈ S) : needed l S i ↔ (l i).s ≠ none :=
  or_iff_right (not_not.mpr hi)

theorem port [Fintype I] (l : I → Pick Y) (S : Finset I) (x y : σ) :
    (A.links l S).port x y ↔
      ∃ i, needed l S i ∧ A.up l S i = x ∧ A.down l S i = y :=
  ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

structure Distinct (A : Socket I Y σ) : Prop where
  left : Injective A.early
  right : Injective A.late
  front : ∀ x z, A.early x ≠ A.loss z
  back : ∀ y z, A.late y ≠ A.gain z

def project (f : σ → Ω) : Socket I Y Ω where
  early := f ∘ A.early
  late := f ∘ A.late
  gain := f ∘ A.gain
  loss := f ∘ A.loss

end Socket
end AH.Fibre.Lane
