module

public import Pairing.BgValid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An interaction table for every permitted choice of the fixed rows -/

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

def Ready.build (H : L.Ready u v p ρ B k N D b a c q)
    (hT : ∀ i, i ∉ T.fixed → L.good b c i)
    {h : L.I × L.I → ℝ} (hv : L.Changes h) :
    Data u v p b (share c a D) where
  I := L.I
  Y := L.Y
  X := L.X
  R := L.R
  names := L.names
  ends := L.ends
  tracks := L.tracks
  pairs := L.pairs
  present := L.present
  d := L.d
  G := L.picked T
  W := T.row L.g L.W
  nn _ _ _ := T.row_nn L.g (L.nn _ _ _)
  D := D
  α := base c D / b
  terms := H.terms hT
  g := T.graph L.g
  origin := L.origin
  dist := ρ
  a := h
  V := L.V
  localV := hv.localV
  costs r w hw hW f hf := by
    refine hv.costs r w hw ?_ f _ (T.on_site hf)
    intro i
    rw [separate,mul_ne_zero_iff] at hW
    have he := (prod_ne_zero_iff.mp hW.2) i (mem_univ _)
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
    exact ⟨x,(T.live (G := L.g) (W := L.W) hx).2.1⟩

include H hT

theorem Ready.rooms {e : L.R} {z : Pick L.Y} (he : (y,z) ∈ (T.graph L.g).menu e) :
    c/units b y.s ≤ ∑ x, T.row L.g L.W (L.g.left e) y x ∧
    c/units b z.s ≤ ∑ x, T.row L.g L.W (L.g.right e) z x := by
  obtain ⟨⟨hi,hj⟩,hm⟩ := T.menu he
  have hp := H.menu _ _ _ hm
  exact ⟨H.lower hi (hT _ hi) hp.1,H.lower hj (hT _ hj) hp.2⟩

theorem Ready.protected : (T.graph L.g).Safe
    (fun i y => Roll.draw (T.row L.g L.W i y)) q := by
  have hs := T.stay L.nn H.sparse
  exact Lane.safe H.pos H.floor H.tiny (fun _ _ _ => T.row_nn L.g (L.nn _ _ _))
    (fun _ _ _ he => (H.rooms hT he).1) (fun _ _ _ he => (H.rooms hT he).2)
    (fun _ _ _ he => (hs _ _ _ he).1) (fun _ _ _ he => (hs _ _ _ he).2)

end Frame
end AH.Fibre.Lane
