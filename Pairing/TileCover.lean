module

public import Pairing.ArrayOrder

/-! # Which active sites a tile contains at an unmarked time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X : Type} {n : ℕ} {R : Pins n X} {p q : Bool} {v : Grid n X} {s : Span n X}

def Span.contains (s : Span n X) (v : Grid n X) :=
  s.site = v.2 ∧ s.lo < v.1 ∧ v.1 < s.hi

theorem Span.BoundedBy.column_iff (h : s.BoundedBy R p q) (hv : R v.1 = none) :
    s.contains v ↔ ∃ i, v = s.pos i := by
  constructor
  · rintro ⟨he,hl,hr⟩
    obtain ⟨i,hi⟩ := (s.pos_iff _).mpr ⟨hl,hr.le⟩
    exact ⟨i,Prod.ext hi.symm he.symm⟩
  rintro ⟨i,rfl⟩
  refine ⟨rfl,(s.loc i).1,lt_of_le_of_ne (s.loc i).2 ?_⟩
  intro he
  rw [he,show R s.hi = some _ from h.last] at hv
  contradiction

theorem Span.BoundedBy.row_iff (h : s.BoundedBy R p q) (hv : R v.1 = none) :
    s.contains v ↔ s.owns p q v := by
  constructor
  · rintro ⟨he,hl,hr⟩
    obtain ⟨i,hi⟩ := (s.active_iff _).mpr ⟨hl,hr⟩
    exact .inr (.inr ⟨i,Prod.ext hi.symm he.symm⟩)
  rintro (⟨_,rfl⟩|⟨_,rfl⟩|⟨i,rfl⟩)
  · change R s.lo = none at hv
    rw [show R s.lo = some _ from h.first] at hv
    contradiction
  · change R s.hi = none at hv
    rw [show R s.hi = some _ from h.last] at hv
    contradiction
  exact ⟨rfl,s.between _⟩

namespace Placed

def covers (v : Grid n X) : Placed n X → Prop
  | .quiet s _ => s.contains v
  | .move s d => s.contains v ∨ d.contains v

variable {P : Placed n X} (L : SqR (Grid n X)) (h : P.valid R) (hv : R v.1 = none)
include h hv

theorem target_iff : P.covers v ↔ ∃ i, v = P.target L i := by
  cases P with
  | quiet s p => exact (show s.BoundedBy R p p from h).column_iff hv
  | move s d =>
    change (s.contains v ∨ d.contains v) ↔ ∃ i, v = s.column d i
    rw [h.1.column_iff hv,h.2.1.column_iff hv]
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      exact ⟨.inr i,rfl⟩
    rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact .inl ⟨i,rfl⟩
    | inr i => exact .inr ⟨i,rfl⟩

theorem source_iff : P.covers v ↔ ∃ i, v = P.source L i := by
  rw [← owns_iff L]
  cases P with
  | quiet s p => exact (show s.BoundedBy R p p from h).row_iff hv
  | move s d => exact or_congr (h.1.row_iff hv) (h.2.1.row_iff hv)

end Placed
end AH.Wick.Clock
