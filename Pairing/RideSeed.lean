module

public import Pairing.RidePaths

/-! # Occupied marks on an unpinned section have one visible tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def onSpan (R : Pins n X) (v : Fin (n+1)) (x : X) :=
  ∃ s : Span n X, s.BoundedBy R true true ∧ s.site = x ∧ s.lo ≤ v ∧ v < s.hi

def seedAt (A : σ → Placed n X) (v : Fin (n+1)) (x : X) (i : σ) :=
  across A i v ∧ (∃ s, A i = .quiet s true) ∧ (A i).enters.2 = x

variable (g : Tiled R L A)
include g

theorem ArrayCore.Tiled.quiet_visible {s : Span n X} (hs : s.BoundedBy R true true)
    {b : s.Idx} (hh : s.pos b ∈ Set.range (position L A)) : ∃ i, A i = .quiet s true := by
  obtain ⟨⟨i,c⟩,he⟩ := hh
  have hq : (Placed.quiet s true).valid R := hs
  rcases Placed.collision (g.valid i) hq (L := L) (i := c) (j := b) he with h|⟨_,_,_,_,_,h,_⟩
  · exact ⟨i,h⟩
  contradiction

theorem onSpan.seed (h : onSpan R v x) (hv : R v = none)
    (hh : (v,x) ∈ Set.range (position L A)) : ∃ i, seedAt A v x i := by
  obtain ⟨s,hs,rfl,hl,hr⟩ := h
  have hn : s.lo ≠ v := by
    intro he
    have ha := hs.first
    rw [atPin,he,hv] at ha
    contradiction
  obtain ⟨b,hb⟩ := (s.pos_iff v).mpr ⟨lt_of_le_of_ne hl hn,hr.le⟩
  obtain ⟨i,hi⟩ := g.quiet_visible hs (b := b) (by rw [Span.pos,hb]; exact hh)
  exact ⟨i,by rw [seedAt,across,hi]; exact ⟨⟨hl,hr⟩,⟨s,rfl⟩,rfl⟩⟩

theorem seedAt.only (hi : seedAt A v x i) (hj : seedAt A v x j) : i = j := by
  obtain ⟨s,hs⟩ := hi.2.1
  obtain ⟨d,hd⟩ := hj.2.1
  obtain ⟨⟨hl,hr⟩,_,hx⟩ := hi
  obtain ⟨⟨hl',hr'⟩,_,hx'⟩ := hj
  rw [hs] at hl hr hx
  rw [hd] at hl' hr' hx'
  have h : s.site = d.site := hx.trans hx'.symm
  have hs' := g.valid i
  have hd' := g.valid j
  rw [hs] at hs'
  rw [hd] at hd'
  change s.lo ≤ v at hl
  change v < s.hi at hr
  change d.lo ≤ v at hl'
  change v < d.hi at hr'
  let t : Fin (n+1) := ⟨v.val+1, by omega⟩
  have ht : v < t := Nat.lt_succ_self _
  obtain ⟨a,ha⟩ := (s.pos_iff t).mpr ⟨hl.trans_lt ht,hr⟩
  obtain ⟨b,hb⟩ := (d.pos_iff t).mpr ⟨hl'.trans_lt ht,hr'⟩
  have he := ((show s.BoundedBy R true true from hs').collision
    (show d.BoundedBy R true true from hd') (i := a) (j := b) (by rw [Span.pos,Span.pos,ha,hb,h])).1
  apply g.enters_inj
  change (A i).enters = (A j).enters
  rw [hs,hd,he]

end AH.Wick.Clock
