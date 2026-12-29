module

public import Pairing.SocketFull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One family of endpoint labels for all subsets of a given assignment -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable (π : σ → Ω)

def owns (l : I → Pick Y) (i : I) (x : Ω) :=
  π (A.early i) = x ∨ π (A.late (l i).y) = x ∨
    ((l i).s ≠ none ∧ (π (A.gain ((l i).s.getD false)) = x ∨
      π (A.loss ((l i).s.getD false)) = x))

def exclusive (l : I → Pick Y) :=
  ∀ i j x, A.owns π l i x → A.owns π l j x → i = j

theorem owners (h : needed l S i) :
    A.owns π l i (π (A.up l S i)) ∧ A.owns π l i (π (A.down l S i)) := by
  rw [up,down]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact ⟨.inr (.inr ⟨(uses hi).mp h,.inl rfl⟩),.inr (.inr ⟨(uses hi).mp h,.inr rfl⟩)⟩
  rw [ite_eq_right hi,ite_eq_right hi]
  exact ⟨.inr (.inl rfl),.inl rfl⟩

variable [Fintype Ω]

def extend (l : I → Pick Y) (P : Finset Ω) :=
  univ.filter fun x => x ∈ P ∨ ∃ i, A.owns π l i x ∧ ∃ y ∈ P, A.owns π l i y

theorem included (l : I → Pick Y) (P : Finset Ω) : P ⊆ A.extend π l P :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,.inl hx⟩

variable {A π} {P : Finset Ω} {x y : Ω}

theorem exclusive.align (ha : A.exclusive π l) (hx : A.owns π l i x) (hy : A.owns π l i y)
    (he : x ∈ A.extend π l P) : y ∈ A.extend π l P := by
  refine mem_filter.mpr ⟨mem_univ _,.inr ⟨i,hy,?_⟩⟩
  rcases (mem_filter.mp he).2 with hp|⟨j,hj,hp⟩
  · exact ⟨x,hp,hx⟩
  exact ha j i x hj hx ▸ hp

end Socket
end AH.Fibre.Lane
