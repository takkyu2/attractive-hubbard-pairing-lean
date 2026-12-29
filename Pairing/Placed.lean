module

public import Pairing.SpanBlock
public import Pairing.Interior

/-! # A physical tile with its two maps to the spacetime lattice -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

inductive Placed (n : ℕ) (X : Type) where
  | quiet (s : Span n X) (p : Bool)
  | move (s d : Span n X)

namespace Placed
variable {X : Type} {n : ℕ} (R : Pins n X) (L : SqR (Grid n X))

def valid : Placed n X → Prop
  | quiet s p => s.BoundedBy R p p
  | move s d => s.BoundedBy R false true ∧ d.BoundedBy R true false ∧ s.Apart d

def tile : Placed n X → Piece
  | quiet s p => .quiet s.len p
  | move s d => .move (L.submatrix s.pos d.pos)

def source : (P : Placed n X) → (P.tile L).Port → Grid n X
  | quiet s p => s.origin p
  | move s d => s.paired d

def target : (P : Placed n X) → (P.tile L).Port → Grid n X
  | quiet s _ => s.pos
  | move s d => s.column d

def primary : (P : Placed n X) → SqR (P.tile L).Port
  | quiet _ _ => 0
  | move s d => directed (L.submatrix s.pos d.pos)

def owns (u : Grid n X) : Placed n X → Prop
  | quiet s p => s.owns p p u
  | move s d => s.owns false true u ∨ d.owns true false u

variable {R} {P : Placed n X}

theorem owns_iff (P : Placed n X) (u : Grid n X) :
    P.owns u ↔ ∃ i, u = P.source L i := by
  cases P with
  | quiet s p =>
    exact ⟨s.owns_origin p,by rintro ⟨i,rfl⟩; exact s.quiet_owns p i⟩
  | move s d =>
    exact ⟨Span.owns_paired,by rintro ⟨i,rfl⟩; exact Span.paired_owns i⟩

theorem source_inj (h : P.valid R) : Function.Injective (P.source L) := by
  cases P with
  | quiet s p => exact s.origin_inj p
  | move s d => exact Span.paired_inj h.2.2

theorem target_inj (h : P.valid R) : Function.Injective (P.target L) := by
  cases P with
  | quiet s p => exact s.pos_inj
  | move s d => exact Span.column_inj h.2.2

theorem core_eq (h : P.valid R) :
    (backbone R).submatrix (P.source L) (P.target L) + P.primary L = (P.tile L).core := by
  cases P with
  | quiet s p =>
    change (backbone R).submatrix (s.origin p) s.pos + 0 = segment s.len p
    rw [add_zero]
    exact Matrix.ext ((show s.BoundedBy R p p from h).quiet)
  | move s d =>
    exact Span.block h.1 h.2.1 h.2.2 _

theorem shield (h : P.valid R) (i : (P.tile L).Port) (v : Grid n X)
    (hv : ∀ j, P.target L j ≠ v) : backbone R (P.source L i) v = 0 := by
  cases P with
  | quiet s p =>
    exact (show s.BoundedBy R p p from h).inside (s.quiet_owns p i) hv
  | move s d =>
    rcases Span.paired_owns (s := s) (d := d) i with hu|hu
    · exact h.1.inside hu (fun j => hv (.inl j))
    exact h.2.1.inside hu (fun j => hv (.inr j))

theorem shield' (h : P.valid R) (i : (P.tile L).Port) (u : Grid n X)
    (hu : ∀ j, P.source L j ≠ u) : backbone R u (P.target L i) = 0 := by
  have hn : ¬P.owns u := fun hx => by
    obtain ⟨j,hj⟩ := (owns_iff L P u).mp hx
    exact hu j hj.symm
  cases P with
  | quiet s p => exact (show s.BoundedBy R p p from h).outside hn i
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i with
    | inl i => exact h.1.outside (fun e => hn (.inl e)) i
    | inr i => exact h.2.1.outside (fun e => hn (.inr e)) i

end Placed
end AH.Wick.Clock
