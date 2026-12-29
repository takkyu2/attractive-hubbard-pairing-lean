module

public import Pairing.StraightBin
public import Pairing.GateService

/-! # The same integer time slot for the candidate length and the physical gate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock

variable {X I J : Type} {n : ℕ} {b : Bin n} {l r l' r' : ℕ}
  {e : J ↪ X} {S : Finset (Coord n)} {T : Record X (side n)} {j k : J}

theorem Interval.marked_ends (hs : b.indices ⊆ S)
    (hi : Interval b (projected e S T) j l r) :
    T (b.stage l) ≠ none ∧ T (b.stage r) ≠ none := by
  obtain ⟨p,hp⟩ := hi.left
  obtain ⟨q,hq⟩ := hi.right
  rw [(projected_mark hs hp.1).mp hp,(projected_mark hs hq.1).mp hq]
  simp

theorem Window.active_iff (hb : Straight b) (hs : b.indices ⊆ S)
    (hw : Window b (projected e S T) j k l r l' r') (u : Fin (side n)) :
    Wire.zIndex n u ∈ Group.active T (stages b (projected e S T) j k (max l l')) ↔
      T u = none ∧ (b.stage l < u ∧ u < b.stage r) ∧ (b.stage l' < u ∧ u < b.stage r') := by
  rw [Group.active,hw.stages_eq,mem_filter]
  have hu : tape T (Wire.zIndex n u) = T u := by simp [tape]
  rw [hu]
  have ha := hw.a.bound
  have hd := hw.d.bound
  have he := hw.a.lt
  have hf := hw.d.lt
  constructor
  · rintro ⟨hi,hv⟩
    obtain ⟨i,hii,hi'⟩ := mem_image.mp hi
    have hu' : b.stage i = u := by rw [Bin.stage,hi',Equiv.symm_apply_apply]
    subst u
    obtain ⟨hi,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hii
    rw [mem_range] at hi
    have h₅ : i ≠ r := by rintro rfl; exact (hw.a.marked_ends hs).2 hv
    have h₆ : i ≠ r' := by rintro rfl; exact (hw.d.marked_ends hs).2 hv
    exact ⟨hv,⟨(hb.lt (he.trans ha) hi).mpr h₁,(hb.lt hi ha).mpr (by omega)⟩,
      (hb.lt (hf.trans hd) hi).mpr h₃,(hb.lt hi hd).mpr (by omega)⟩
  rintro ⟨hv,⟨h₁,h₂⟩,h₃,h₄⟩
  obtain ⟨i,h₅,h₆,rfl⟩ := hb.middle ha he h₁ h₂
  have hi := h₆.trans ha
  have := (hb.lt (hf.trans hd) hi).mp h₃
  have := (hb.lt hi hd).mp h₄
  exact ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩,
    by simp [Bin.stage]⟩,hv⟩

variable [Fintype X] [Fintype I] [AddCommGroup X]

theorem inside_stage (hb : Straight b) (hs : b.indices ⊆ S)
    (hi : Interval b (projected e S T) j l r)
    {u : Fin (side n)} (hu : T u = none) (a : Index X I) :
    let s := fineSpan I (e j) hb hi.lt hi.bound
    s.lo < gateSlot u a ∧ gateSlot u a ≤ s.hi ↔ b.stage l < u ∧ u < b.stage r := by
  have h₁ : u ≠ b.stage l := by rintro rfl; exact (hi.marked_ends hs).1 hu
  have h₂ : gateSlot u a ≠ pinSlot X I (b.stage r) := by
    intro he
    have h₃ := (stamp_inj.mp he).1
    exact (hi.marked_ends hs).2 (h₃ ▸ hu)
  change pinSlot X I (b.stage l) < gateSlot u a ∧ gateSlot u a ≤ pinSlot X I (b.stage r) ↔ _
  rw [le_iff_lt_or_eq,or_iff_left h₂]
  exact Sweep.slot_mem h₁

end AH.Census.Group
