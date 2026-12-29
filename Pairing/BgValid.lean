module

public import Pairing.BgDegree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retain half the initial mass for every permitted choice -/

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

include H

theorem Ready.lower (hi : i ∉ T.fixed) (hg : L.good b c i) (hy : L.permit i y) :
    c/units b y.s ≤ ∑ x, T.row L.g L.W i y x := by
  have hu := units_pos H.pos y.s
  have ht : 0 ≤ L.risk b c q y := div_nonneg (mul_nonneg H.tiny H.floor.le) hu.le
  have hc := T.lower hi (fun x => L.nn i y x) H.sparse ht
  have hh : ((Background.edges L.g i).card:ℝ) * L.risk b c q y ≤ c/units b y.s := by
    unfold risk
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left H.floor.le (H.available _)) hu.le
  linarith only [hc,hh,show 2*(c/units b y.s) ≤ ∑ x, L.W i y x from by
    rw [← mul_div_assoc]; exact hg y hy]

theorem Ready.upper (T : L.Lock) (i : L.I) (y : L.Y) :
    (∑ x, T.row L.g L.W i ⟨y,none⟩ x) ≤ a/b :=
  (sum_le_sum fun _ _ => T.row_le L.g (L.nn _ _ _)).trans (H.capSum i y)

omit H [Fintype C] [Fintype E] in
theorem offers {z : C} (hp : possible u v p (L.picked T) i z) :
    i ∉ T.fixed ∧ possible u v p L.G i z := by
  obtain ⟨l,d,hl,hd⟩ := hp
  have hh : i ∉ T.fixed ∧ eligible u v p L.G i l := by
    rcases l with z|z|e
    · exact hl
    · exact hl
    rcases hl with h|h
    · exact ⟨h.1,.inl h.2⟩
    exact ⟨h.1,.inr h.2⟩
  exact ⟨hh.1,l,d,hh.2,hd⟩

include hT in
theorem Ready.terms :
    Terms u v p L.d (amount (T.row L.g L.W) b) (L.picked T)
      D (base c D / b) (share c a D) := by
  refine Lane.terms H.pos H.floor H.top (fun _ _ _ => T.row_nn L.g (L.nn _ _ _))
    H.degree (H.upper T) (fun i y hp => ?_) (fun i y z hp he => ?_)
  · obtain ⟨hi,hp⟩ := offers hp
    exact H.lower hi (hT i hi) (H.ordinary i y hp)
  exact H.lower hp.1 (hT i hp.1) (H.source i y z hp.2 he)

end Frame
end AH.Fibre.Lane
