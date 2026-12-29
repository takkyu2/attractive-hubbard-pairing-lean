module

public import Pairing.SocketSets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An extension of the partial determinant to arbitrary input labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable [Fintype I] [Fintype σ] [DecidableEq σ]

def fill (d : I → Option (Pick Y)) (S : Finset I) (M : SqR σ) :=
  if h : ∃ q : (I ≃ Y) × (I → Option Bool),
      singly q.2 ∧ snap (· ∈ S) (line q.1 q.2) = d
    then (A.links (line h.choose.1 h.choose.2) S).value M
    else 0

def mass (l : I → Pick Y) (S : Finset I) (M : SqR σ) :=
  A.fill (snap (· ∈ S) l) S M

theorem agree (h : ∀ i ∈ S, l i = l' i) (M : SqR σ) : A.mass l S M = A.mass l' S M := by
  have he : snap (· ∈ S) l = snap (· ∈ S) l' := by
    funext i
    by_cases hi : i ∈ S
    · simp only [snap,ite_eq_left hi,h i hi]
    simp [snap,hi]
  rw [mass,mass,he]

variable {A}

theorem Distinct.mass (h : A.Distinct) (hw : singly w)
    (r : I ≃ Y) (S : Finset I) (M : SqR σ) :
    A.mass (line r w) S M = (A.links (line r w) S).value M := by
  have hs : ∃ q : (I ≃ Y) × (I → Option Bool),
      singly q.2 ∧ snap (· ∈ S) (line q.1 q.2) = snap (· ∈ S) (line r w) :=
    ⟨⟨r,w⟩,hw,rfl⟩
  rw [Socket.mass,fill,dite_eq_left hs]
  refine h.exact hs.choose_spec.1 hw ?_ _
  intro i hi
  simpa only [snap,ite_eq_left hi,Option.some.injEq] using congrFun hs.choose_spec.2 i

end Socket
end AH.Fibre.Lane
