module

public import Pairing.TollGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting each interacting partner once in the addition of one path -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Tolls
variable (D : Tolls I Y X) {f : I → X} {a b : Pick Y} {x y : X}
local notation "ℓ" => line r w
variable [Fintype I] [Fintype Y]
local notation "G₀" => D.graph

theorem once : Injective (fun e => ((G₀).left e,(G₀).right e)) :=
  fun _ _ h => Subtype.ext h

def serves (i j : I) (e : D.Edge) :=
  ((G₀).left e = i ∧ (G₀).right e = j) ∨ ((G₀).right e = i ∧ (G₀).left e = j)

def partner (i : I) (e : D.Edge) := if (G₀).left e = i then (G₀).right e else (G₀).left e

theorem serve (h : D.range i j ≤ D.reach) (hn : i ≠ j) : ∃ e, D.serves i j e := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne hn) with h'|h'
  · exact ⟨⟨(i,j),h',h⟩,.inl ⟨rfl,rfl⟩⟩
  rw [D.symm] at h
  exact ⟨⟨(j,i),h',h⟩,.inr ⟨rfl,rfl⟩⟩

theorem single {e e' : D.Edge} (he : D.serves i j e) (he' : D.serves i j e') : e = e' := by
  have h : index ((G₀).left e) < index ((G₀).right e) := e.property.1
  have h' : index ((G₀).left e') < index ((G₀).right e') := e'.property.1
  apply D.once
  dsimp only
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases he' with ⟨hc,hd⟩|⟨hc,hd⟩ <;>
    rw [ha,hb] at h ⊢ <;> rw [hc,hd] at h' ⊢
  · exact (lt_asymm h h').elim
  exact (lt_asymm h h').elim

theorem identify {e : D.Edge} (he : D.serves i j e) : D.partner i e = j := by
  have h := (G₀).distinct e
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [partner,h]

theorem near {e : D.Edge} (he : D.serves i j e) : D.range i j ≤ D.reach := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.property.2
  rw [D.symm]
  exact e.property.2

theorem served {e : D.Edge} (he : e ∈ Socket.joined G₀ i S) :
    D.serves i (D.partner i e) e ∧ D.partner i e ∈ S := by
  have h := (G₀).distinct e
  rcases (mem_filter.mp he).2 with ⟨rfl,hm⟩|⟨rfl,hm⟩ <;> simp [serves,partner,h,hm]

theorem fee_eq {e : D.Edge} (he : D.serves i j e) (l : I → Pick Y) (f : I → X) :
    (G₀).value l f e = D.fee i j (l i) (l j) (f i) (f j) := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [D.fee_flip]
  rfl

end Tolls
end AH.Fibre.Lane
