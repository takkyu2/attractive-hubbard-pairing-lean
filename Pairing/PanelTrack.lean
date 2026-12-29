module

public import Pairing.Panel
public import Pairing.PinCollision

/-! # The clock stages common to all gate directions in a fixed interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Panel
open Records Wick.Clock

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {p q : Bool}

abbrev Strip (X I : Type) [Fintype X] [Fintype I] (N : ℕ) :=
  Span (Depth N (width X I)) X

def track (T : Record X N) (s : Strip X I N) :=
  univ.filter fun u => T u = none ∧ ∃ l : Index X I, s.lo < gateSlot u l ∧ gateSlot u l < s.hi

variable {s d : Strip X I N} {u : Fin N}

theorem active (h : s.BoundedBy (finePins I T) p q) (a : Index X I) :
    u ∈ track T s ↔ T u = none ∧ s.lo < gateSlot u a ∧ gateSlot u a < s.hi := by
  simp only [track,mem_filter,mem_univ,true_and]
  refine ⟨?_,fun ⟨hu,h₁,h₂⟩ => ⟨hu,a,h₁,h₂⟩⟩
  rintro ⟨hu,l,hl⟩
  obtain ⟨i,hi,he⟩ := (fine_some I T).mp h.first
  obtain ⟨j,hj,_⟩ := (fine_some I T).mp h.last
  have hn : u ≠ i := by rintro rfl; rw [hu] at he; contradiction
  rw [← hi,← hj,gateSlot,slot_mem hn] at hl
  rw [← hi,← hj,gateSlot,slot_mem hn]
  exact ⟨hu,hl⟩

omit [AddCommGroup X] in
theorem quiet_foot (T : Record X N) (s : Strip X I N) (p : Bool) :
    foot I T (.quiet s p) = (track T s).image (fun u => (u,s.site)) := by
  ext ⟨u,z⟩
  rw [foot,mem_filter,mem_image]
  simp only [mem_univ,true_and,track,mem_filter,Placed.covers,Span.contains,Prod.mk.injEq]
  constructor
  · rintro ⟨hu,l,he,h₁,h₂⟩
    exact ⟨u,⟨hu,l,h₁,h₂⟩,rfl,he⟩
  rintro ⟨i,⟨hi,l,h₁,h₂⟩,rfl,he⟩
  exact ⟨hi,l,he,h₁,h₂⟩

omit [AddCommGroup X] in
theorem move_foot (T : Record X N) (s d : Strip X I N) :
    foot I T (.move s d) = foot I T (.quiet s false) ∪ foot I T (.quiet d true) := by
  ext z
  rw [foot,mem_filter,mem_union,foot,foot,mem_filter,mem_filter]
  simp only [mem_univ,true_and,Placed.covers,exists_or,and_or_left]

end AH.Sweep.Panel
