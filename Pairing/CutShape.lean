module

public import Pairing.StreamLaw
public import Pairing.RideSeed

/-! # Transporting an occupied interval from one overlay to another -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

open Pulse

variable {n : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {T T₁ T₂ : Record X (side n)} {s : Strip X I (side n)}
    {x : X} {v : Stamp (side n) (Sweep.width X I)}
    {f g : Node X I (side n) → ℝ}

theorem transport_bits (hc : sameClock T₁ T₂)
    (ha : pinned I T₁ f) (hb : pinned I T₂ g)
    (hf : s.BoundedBy (finePins I T₁) true true)
    (he : gradient f s = gradient g s)
    (hp : f s.left = g s.left ∨ f s.right = g s.right) :
    s.BoundedBy (finePins I T₂) true true := by
  obtain ⟨p,q,hq⟩ := (show uncolored I T₁ s from ⟨_,_,hf⟩).copy hc
  have hh : bit p = bit q := by
    rw [ha.difference hf,hb.difference hq,sub_self] at he
    exact (sub_eq_zero.mp he.symm).symm
  obtain rfl := field_bit_eq hh
  have ht : p = true := by
    apply field_bit_eq
    rcases hp with hl|hr
    · exact (hb _ _ _ hq.first).trans (hl.symm.trans (ha _ _ _ hf.first).symm)
    exact (hb _ _ _ hq.last).trans (hr.symm.trans (ha _ _ _ hf.last).symm)
  subst p
  exact hq

theorem transport_span (hc : sameClock T T₁) (hd : sameClock T T₂)
    (ha : pinned I T₁ f) (hb : pinned I T₂ g)
    (he : ∀ s : Strip X I (side n), uncolored I T s → s.lo ≤ v → v < s.hi →
      gradient f s = gradient g s ∧ (f s.left = g s.left ∨ f s.right = g s.right)) :
    onSpan (finePins I T₁) v x ↔ onSpan (finePins I T₂) v x := by
  constructor
  · rintro ⟨s,hs,hx,hl,hr⟩
    have h := he _ ((show uncolored I T₁ s from ⟨_,_,hs⟩).copy hc.swap) hl hr
    exact ⟨s,transport_bits (fun i y => (hc i y).symm.trans (hd i y)) ha hb hs h.1 h.2,hx,hl,hr⟩
  rintro ⟨s,hs,hx,hl,hr⟩
  have h := he _ ((show uncolored I T₂ s from ⟨_,_,hs⟩).copy hd.swap) hl hr
  exact ⟨s,transport_bits (fun i y => (hd i y).symm.trans (hc i y)) hb ha hs h.1.symm
    (h.2.imp Eq.symm Eq.symm),hx,hl,hr⟩

end AH.Census.Group
