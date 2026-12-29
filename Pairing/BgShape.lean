module

public import Pairing.BgBuild
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior conditioning preserves local ranges, caps and ordered edge uniqueness -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Frame
variable (L : Frame C) (T : L.Lock) {i : L.I} {y : Pick L.Y} {x : L.X}

variable {L T} (H : L.Ready u v p ρ B k N D b a c q)
    (hT : ∀ i, i ∉ T.fixed → L.good b c i)
variable {h : L.I × L.I → ℝ} (hv : L.Changes h)
local notation "L₁" => H.build hT hv

theorem Ready.shape : (L₁).Local ρ k N := by
  refine ⟨rfl,fun i z hi => H.reach i z hi.2,H.names,H.ends,H.once,H.close,?_,?_⟩
  · intro i y s he
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
    exact H.short _ _ _ (T.live (G := L.g) (W := L.W) hx).2.1
  intro e y z he
  have hh := H.rooms hT he
  exact ⟨((div_pos H.floor (units_pos H.pos _)).trans_le hh.1).ne',
    ((div_pos H.floor (units_pos H.pos _)).trans_le hh.2).ne'⟩

def weight (L : Frame C) (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :=
  (∏ i, L.W i (line r w i) (f i)) * L.g.tiltFactor L.V (line r w) f

theorem Ready.identity (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :
    (L₁).cellWeight r w f = if T.agrees (line r w) f then L.weight r w f else 0 := by
  change (∏ i, T.row L.g L.W i (line r w i) (f i)) *
    (T.graph L.g).tiltFactor L.V (line r w) f = _
  simp only [weight,Graph.tiltFactor,← mul_assoc,T.split_all,ite_mul,zero_mul]

end Frame
end AH.Fibre.Lane
