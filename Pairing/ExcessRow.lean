module

public import Pairing.ArrayOrder

/-! # A remaining off-site hop cannot run from an excess row into its own tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {L : SqR (Grid n X)}

theorem Placed.excess_entry (D : Placed n X) (i j : (D.tile L).Port)
    (hy : (D.tile L).excess i = true) (he : (D.source L i).2 ≠ (D.target L j).2) :
    D.primary L i j = L (D.source L i) (D.target L j) := by
  cases D with
  | quiet s p => contradiction
  | move s d =>
    change Span.JoinedIdx s d at i j
    cases i with
    | inr i => contradiction
    | inl i =>
      cases j with
      | inl j => exact (he rfl).elim
      | inr j => rfl

theorem Placed.cross_entry (D : Placed n X) (i j : (D.tile L).Port)
    (hy : (D.tile L).excess i = true) (hx : (D.tile L).shortage j = true) :
    D.primary L i j = L (D.source L i) (D.target L j) := by
  cases D with
  | quiet s p => contradiction
  | move s d =>
    change Span.JoinedIdx s d at i j
    cases i <;> cases j <;> first | contradiction | rfl

theorem Placed.excess_pos (D : Placed n X) (i : (D.tile L).Port)
    (hy : (D.tile L).excess i = true) :
    ∃ s d, D = .move s d ∧ ∃ j, D.source L i = s.pos j := by
  cases D with
  | quiet s p => contradiction
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i with
    | inl i => exact ⟨s,d,rfl,i,rfl⟩
    | inr i => contradiction

theorem Placed.shortage_pos (D : Placed n X) (i : (D.tile L).Port)
    (hx : (D.tile L).shortage i = true) :
    ∃ s d, D = .move s d ∧ ∃ j, D.target L i = d.pos j := by
  cases D with
  | quiet s p => contradiction
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i with
    | inl i => contradiction
    | inr i => exact ⟨s,d,rfl,i,rfl⟩

namespace ArrayCore
variable [LinearOrder σ] {A : σ → Placed n X}

theorem excess_cross {i j : Labels L A} (hn : remainder L A i j ≠ 0)
    (hy : (pieces L A i.1).excess i.2 = true)
    (he : (origin L A i).2 ≠ (position L A j).2) : i.1 ≠ j.1 := by
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  intro h
  change s = t at h
  subst t
  apply hn
  rw [remainder,Matrix.sub_apply,sub_eq_zero,primary,blockDiagonal'_apply_eq]
  exact (Placed.excess_entry (A s) i j hy he).symm

theorem cross_charges {i j : Labels L A} (hn : remainder L A i j ≠ 0)
    (hy : (pieces L A i.1).excess i.2 = true)
    (hx : (pieces L A j.1).shortage j.2 = true) : i.1 ≠ j.1 := by
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  intro h
  change s = t at h
  subst t
  apply hn
  rw [remainder,Matrix.sub_apply,sub_eq_zero,primary,blockDiagonal'_apply_eq]
  exact (Placed.cross_entry (A s) i j hy hx).symm

theorem charged_of_excess {D : Piece} {i : D.Port} (he : D.excess i = true) :
    D.charged = true := by
  cases D with
  | quiet s p => contradiction
  | move s => rfl

end ArrayCore
end AH.Wick.Clock
