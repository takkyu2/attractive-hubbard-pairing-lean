module

public import Pairing.SocketPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ownership on three distinct time planes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

structure Planes (A : Socket I Y σ) : Prop extends A.Distinct where
  cut : ∀ i y, A.early i ≠ A.late y
  first : ∀ x z, A.early x ≠ A.gain z
  last : ∀ y z, A.late y ≠ A.loss z

variable {A} {π : σ → Ω}

theorem Distinct.lift (h : (A.project π).Distinct) : A.Distinct :=
  ⟨fun _ _ e => h.left (congrArg π e),fun _ _ e => h.right (congrArg π e),
    fun _ _ e => h.front _ _ (congrArg π e),fun _ _ e => h.back _ _ (congrArg π e)⟩

theorem Planes.owned (h : (A.project π).Planes) (r : I ≃ Y) (hw : singly w) :
    A.exclusive π (line r w) := by
  intro i j x hi hj
  rcases hi with hi|hi|⟨hn,hi⟩ <;> rcases hj with hj|hj|⟨hm,hj⟩
  · exact h.left (hi.trans hj.symm)
  · exact (h.cut i (r j) (hi.trans hj.symm)).elim
  · rcases hj with hj|hj
    · exact (h.first i _ (hi.trans hj.symm)).elim
    exact (h.front i _ (hi.trans hj.symm)).elim
  · exact (h.cut j (r i) (hj.trans hi.symm)).elim
  · exact r.injective (h.right (hi.trans hj.symm))
  · rcases hj with hj|hj
    · exact (h.back (r i) _ (hi.trans hj.symm)).elim
    exact (h.last (r i) _ (hi.trans hj.symm)).elim
  · rcases hi with hi|hi
    · exact (h.first j _ (hj.trans hi.symm)).elim
    exact (h.front j _ (hj.trans hi.symm)).elim
  · rcases hi with hi|hi
    · exact (h.back (r j) _ (hj.trans hi.symm)).elim
    exact (h.last (r j) _ (hj.trans hi.symm)).elim
  exact singly.unique hw hn hm

end Socket
end AH.Fibre.Lane
