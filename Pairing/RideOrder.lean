module

public import Pairing.RidePin

/-! # Every component is ordered, with at most one tile at a given cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def link (A : σ → Placed n X) (i j : σ) := (A i).leaves = (A j).enters
abbrev Ride (A : σ → Placed n X) := ReflTransGen (link A)

def sameRide (A : σ → Placed n X) (i j : σ) := Ride A i j ∨ Ride A j i

def Progress (A : σ → Placed n X) := ∀ i, (A i).enters.1 < (A i).leaves.1

def across (A : σ → Placed n X) (i : σ) (u : Fin (n+1)) :=
  (A i).enters.1 ≤ u ∧ u < (A i).leaves.1

theorem Ride.order (h : Ride A i j) (hp : Progress A) :
    i = j ∨ (A i).leaves.1 ≤ (A j).enters.1 := by
  induction h with
  | refl => exact .inl rfl
  | @tail b c _ hl ih =>
    right
    have he : (A b).leaves = (A c).enters := hl
    rw [← he]
    rcases ih with rfl|hh
    · exact le_rfl
    exact hh.trans (hp b).le

theorem Ride.coincide (h : Ride A i j) (hp : Progress A)
    (hi : across A i u) (hj : across A j u) : i = j :=
  h.order hp |>.resolve_right fun he => hi.2.not_ge (he.trans hj.1)

theorem sameRide.symm (h : sameRide A i j) : sameRide A j i := Or.symm h

theorem sameRide.coincide (h : sameRide A i j) (hp : Progress A)
    (hi : across A i u) (hj : across A j u) : i = j := by
  rcases h with h|h
  · exact Ride.coincide h hp hi hj
  exact (Ride.coincide h hp hj hi).symm

variable (g : Tiled R L A)
include g

theorem sameRide.trans (ha : sameRide A i j) (hb : sameRide A j k) : sameRide A i k := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact .inl (ha.trans hb)
  · have h : Relator.RightUnique (Function.swap (link A)) := by
      intro a b c h₁ h₂
      exact g.leaves_inj ((show (A b).leaves = (A a).enters from h₁).trans
        (show (A c).leaves = (A a).enters from h₂).symm)
    have he := ReflTransGen.total_of_right_unique h (reflTransGen_swap.mpr ha) (reflTransGen_swap.mpr hb)
    exact he.elim (fun h' => .inr (reflTransGen_swap.mp h')) (fun h' => .inl (reflTransGen_swap.mp h'))
  · have h : Relator.RightUnique (link A) := by
      intro a b c h₁ h₂
      exact g.enters_inj ((show (A a).leaves = (A b).enters from h₁).symm.trans
        (show (A a).leaves = (A c).enters from h₂))
    exact ReflTransGen.total_of_right_unique h ha hb
  exact .inr (hb.trans ha)

theorem Ride.mark (h : Ride A i j) : (A i).live = (A j).live := by
  induction h with
  | refl => rfl
  | @tail b c _ hl ih =>
    have he : (A b).leaves = (A c).enters := hl
    have ha := (Placed.live_pins (g.valid b)).2
    rw [he] at ha
    exact ih.trans (Prod.mk.inj (Option.some.inj
      (ha.symm.trans (Placed.live_pins (g.valid c)).1))).2

theorem sameRide.mark (h : sameRide A i j) : (A i).live = (A j).live :=
  h.elim (Ride.mark g) (fun h' => (Ride.mark g h').symm)

end AH.Wick.Clock
