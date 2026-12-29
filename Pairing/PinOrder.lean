module

public import Pairing.Placed

/-! # The timestamp order inherited by a neutral block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} {s : Span n X} {p : Bool} {R : Pins n X}

theorem Span.BoundedBy.free_target (h : s.BoundedBy R p p) (i : s.Idx)
    (hi : R (s.pos i).1 = none) : ∃ k : Fin s.len, i = k.castSucc := by
  revert hi
  refine Fin.lastCases ?_ (fun k _ => ⟨k,rfl⟩) i
  rw [s.pos_last]
  intro he
  have hh : R s.hi = some (s.site,p) := h.last
  change R s.hi = none at he
  rw [he] at hh
  contradiction

theorem Span.BoundedBy.free_source (h : s.BoundedBy R p p) (i : s.Idx)
    (hi : R (s.origin p i).1 = none) : ∃ k : Fin s.len, i = active p k := by
  cases p
  · change R (s.before i).1 = none at hi
    revert hi
    refine Fin.cases ?_ (fun k _ => ⟨k,rfl⟩) i
    rw [s.before_zero]
    intro he
    have hh : R s.lo = some (s.site,false) := h.first
    change R s.lo = none at he
    rw [he] at hh
    contradiction
  exact h.free_target i hi

theorem Placed.order {P : Placed n X} (L : SqR (Grid n X))
    (hv : P.valid R) (hp : (P.tile L).charged = false) (i j : (P.tile L).Port)
    (hi : R (P.target L i).1 = none) (hj : R (P.source L j).1 = none)
    {q : Prop} (hq : (P.target L i).1 ≤ (P.source L j).1 ↔ q) :
    (P.tile L).inOrder q i j := by
  cases P with
  | move s d => cases (show true = false from hp)
  | quiet s p =>
    change s.Idx at i j
    change s.BoundedBy R p p at hv
    obtain ⟨a,rfl⟩ := hv.free_target i hi
    obtain ⟨b,rfl⟩ := hv.free_source j hj
    change (s.pos a.castSucc).1 ≤ (s.origin p (active p b)).1 ↔ q at hq
    rw [Span.core_origin] at hq
    exact ⟨a,b,rfl,rfl,(s.strict.le_iff_le (a := a.castSucc) (b := b.castSucc)).symm.trans hq⟩

end AH.Wick.Clock
