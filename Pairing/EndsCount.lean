module

public import Pairing.EndsTied
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common external multiplicity cancels from a one-record edit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ ι τ : Type} {C D E F : Ends σ} {M N : SqR σ}
  {r c : ι → σ} {r' c' : τ → σ} {χ : σ → ℝ}
open Patch

def out (C : Ends σ) (r : ι → σ) :=
  fun z : {x : C.idx // C.row x ∉ Set.range r} => C.row z.val

theorem split (C : Ends σ) (r : ι → σ) :
    C.count = (C.sub r).count + Fintype.card {x : C.idx // C.row x ∉ Set.range r} := by
  have he := Fintype.card_congr (Equiv.sumCompl (fun z : C.idx => C.row z ∈ Set.range r))
  rw [Fintype.card_sum] at he
  exact he.symm

theorem outside (C : Ends σ) (r : ι → σ) (i : σ) :
    i ∈ Set.range (C.out r) ↔ i ∉ Set.range r ∧ ∃ j, C.port i j := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.property,C.col x.val,x.val,rfl,rfl⟩
  rintro ⟨hi,j,x,rfl,rfl⟩
  exact ⟨⟨x,hi⟩,rfl⟩

theorem Tied.count (h : Tied C D r c χ) (hr : Set.range r = Set.range r')
    (hx : ∀ i, χ i = 0 → i ∈ Set.range r) :
    ∃ q, C.count = (C.sub r).count + q ∧ D.count = (D.sub r').count + q := by
  have he : Set.range (C.out r) = Set.range (D.out r') := by
    ext i
    rw [outside,outside,← hr]
    by_cases hi : i ∈ Set.range r
    · simp only [hi,not_true_eq_false,false_and]
    simp only [h.common i _ (fun hz => hi (hx i hz))]
  have h₁ : Function.Injective (C.out r) := fun _ _ eq => Subtype.ext (h.before eq)
  have h₂ : Function.Injective (D.out r') := fun _ _ eq => Subtype.ext (h.after eq)
  obtain ⟨e,_⟩ := relabel h₁ h₂ he
  refine ⟨_,split C r,?_⟩
  rw [Fintype.card_congr e]
  exact split D r'

end Ends
end AH.Wick.Clock
