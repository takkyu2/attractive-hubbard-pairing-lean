module

public import Pairing.RideComplete
public import Pairing.CurveMask

/-! # An actual column protects the simultaneous positions of all recorded paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

theorem follows.column {P : Placed n X} {γ : Fin (n+1) → X} (h : follows γ P)
    (L : SqR (Grid n X)) (hl : P.enters.1 < v) (hr : v ≤ P.leaves.1) :
    ∃ b, P.target L b = (v,γ v) := by
  apply (P.leg_iff L _).mpr
  have aux (s : Span n X) (ha : s.lo < v) (hb : v ≤ s.hi) (hc : γ v = s.site) :
      ∃ b, s.pos b = (v,γ v) := by
    obtain ⟨b,he⟩ := (s.pos_iff _).mpr ⟨ha,hb⟩
    exact ⟨b,by rw [Span.pos,he,hc]⟩
  cases P with
  | quiet s p => exact ⟨s,rfl,aux s hl hr (h _ hl hr)⟩
  | move s d =>
    obtain ⟨z,hs,_,_,hd,he⟩ := h
    rcases le_or_gt v z with h'|h'
    · exact ⟨d,.inr rfl,aux d hl (h'.trans hd.le) ((he _ hl hr).trans (ite_eq_left h'))⟩
    exact ⟨s,.inl rfl,aux s (hs.trans h') hr ((he _ hl hr).trans (ite_eq_right h'.not_ge))⟩

variable {m : κ → ℕ} {f : ∀ l, Fin (m l+2) → σ} {γ : κ → Fin (n+1) → X}
    (p : Paths A u m f) (g : Tiled R L A) (h : ∀ l b, follows (γ l) (A (f l b)))
    (ht : ∀ l, across A (Paths.finish f l) w) (hl : u < v) (hr : v ≤ w)
include p g h ht hl hr

theorem Paths.simultaneous : Function.Injective (fun l => γ l v) := by
  intro a b he
  obtain ⟨i',hi,hi'⟩ := p.intervals a v hl (hr.trans (ht a).2.le)
  obtain ⟨j',hj,hj'⟩ := p.intervals b v hl (hr.trans (ht b).2.le)
  obtain ⟨k,hk⟩ := (h a i').column L hi hi'
  obtain ⟨k',hk'⟩ := (h b j').column L hj hj'
  change γ a v = γ b v at he
  rw [he] at hk
  exact (p.shared g a i' b j' (of_not_not fun hn => g.disjoint _ _ hn k k'
    (hk.trans hk'.symm))).1

theorem Paths.occupied {b : Bool} (hv : atPin R v x b) {l : κ} (he : γ l v = x) :
    b = true := by
  obtain ⟨a,ha,ha'⟩ := p.intervals l v hl (hr.trans (ht l).2.le)
  have hp := (h l a).pin (g.valid _) (z := (v,x)) ha ha' hv he
  have hx := (Placed.live_pins (g.valid (f l a))).2
  rw [hp,p.live] at hx
  exact (Prod.mk.inj (Option.some.inj (hv.symm.trans hx))).2

end AH.Wick.Clock
