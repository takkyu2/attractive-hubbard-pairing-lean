module

public import Pairing.Paths
import Mathlib.Logic.Relation

/-! # The columns next to an occupied pin determine its incoming and outgoing tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable {s : Span n X} {p q : Bool} {P : Placed n X}

theorem Span.BoundedBy.pin_left (h : s.BoundedBy R p q) (hv : atPin R v x true)
    (hu : u.val = v.val+1) {b : s.Idx} (he : s.pos b = (u,x)) :
    s.left = (v,x) ∧ p = true := by
  have hx : s.site = x := congrArg Prod.snd he
  subst x
  have ht : s.time b = u := congrArg Prod.fst he
  have hm := s.loc b
  have h₁ : s.lo = v := by
    by_contra hn
    exact h.middle v (by omega) (by omega) true hv
  subst v
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (h.first.symm.trans hv))).2⟩

theorem Span.BoundedBy.pin_right (h : s.BoundedBy R p q) (hv : atPin R v x true)
    {b : s.Idx} (he : s.pos b = (v,x)) : s.right = (v,x) ∧ q = true := by
  have hx : s.site = x := congrArg Prod.snd he
  subst x
  have ht : s.time b = v := congrArg Prod.fst he
  have hm := s.loc b
  have h₁ : s.hi = v := by
    by_contra hn
    exact h.middle v (by omega) (by omega) true hv
  clear ht
  subst v
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (h.last.symm.trans hv))).2⟩

theorem Placed.from_pin (h : P.valid R) (hl : P.leg s) (hv : atPin R v x true)
    (hu : u.val = v.val+1) {b : s.Idx} (he : s.pos b = (u,x)) :
    P.enters = (v,x) ∧ P.live = true := by
  cases P with
  | quiet a p =>
    change s = a at hl
    subst a
    exact (show s.BoundedBy R p p from h).pin_left hv hu he
  | move a d =>
    change s = a ∨ s = d at hl
    rcases hl with rfl|rfl
    · have := (h.1.pin_left hv hu he).2
      contradiction
    exact ⟨(h.2.1.pin_left hv hu he).1,rfl⟩

theorem Placed.to_pin (h : P.valid R) (hl : P.leg s) (hv : atPin R v x true)
    {b : s.Idx} (he : s.pos b = (v,x)) :
    P.leaves = (v,x) ∧ P.live = true := by
  cases P with
  | quiet a p =>
    change s = a at hl
    subst a
    exact (show s.BoundedBy R p p from h).pin_right hv he
  | move a d =>
    change s = a ∨ s = d at hl
    rcases hl with rfl|rfl
    · exact ⟨(h.1.pin_right hv he).1,rfl⟩
    have := (h.2.1.pin_right hv he).2
    contradiction

theorem ArrayCore.Tiled.next_pin (g : Tiled R L A) (hv : atPin R v x true)
    (hu : u.val = v.val+1) (hh : (u,x) ∈ Set.range (position L A)) :
    ∃ j, (A j).enters = (v,x) ∧ (A j).live = true := by
  obtain ⟨s,⟨j,h⟩,b,he⟩ := (carried_iff ..).mp hh
  exact ⟨j,Placed.from_pin (g.valid _) h hv hu he⟩

theorem ArrayCore.Tiled.prev_pin (g : Tiled R L A) (hv : atPin R v x true)
    (hh : (v,x) ∈ Set.range (position L A)) :
    ∃ j, (A j).leaves = (v,x) ∧ (A j).live = true := by
  obtain ⟨s,⟨j,h⟩,b,he⟩ := (carried_iff ..).mp hh
  exact ⟨j,Placed.to_pin (g.valid _) h hv he⟩

end AH.Wick.Clock
