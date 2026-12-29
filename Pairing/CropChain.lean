module

public import Pairing.CropExit
public import Pairing.RideTrace

/-! # Temporal monotonicity and spatial constancy between changes of site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def relocates (A : σ → Placed n X) (i : σ) := (A i).enters.2 ≠ (A i).leaves.2

def withinSites (A : σ → Placed n X) (Z : Finset X) (i j : σ) :=
  ∀ k, Ride A i k → Ride A k j → (A k).enters.2 ∈ Z ∧ (A k).leaves.2 ∈ Z

theorem link_sites (A : σ → Placed n X) (i j) (h : link A i j) :
    (A i).leaves.2 = (A j).enters.2 := congrArg Prod.snd h

variable (hp : Progress A)
include hp

theorem link_time (i j) (h : link A i j) :
    (A i).enters.1.val < (A j).enters.1.val := by
  have he : (A i).leaves.1 = (A j).enters.1 := congrArg Prod.fst h
  exact (hp _).trans_eq he

theorem link_rev (i j) (h : Function.swap (link A) i j) :
    n - (A i).enters.1.val < n - (A j).enters.1.val := by
  have := link_time hp j i h
  omega

theorem Ride.before (s : Ride A i j) (h : ∀ a, Ride A i a → Ride A a j → a ≠ j → ¬relocates A a) :
    (A i).enters.2 = (A j).enters.2 :=
  Segment.flat_before (x := fun a => (A a).enters.2) (y := fun a => (A a).leaves.2)
      (r := link A) (f := fun a => (A a).enters.1.val)
      (link_sites A) (link_time hp) s fun a ha hb hc => of_not_not (h a ha hb hc)

theorem Ride.after (s : Ride A i j) (h : ∀ a, Ride A i a → Ride A a j → a ≠ i → ¬relocates A a) :
    (A i).leaves.2 = (A j).leaves.2 :=
  Segment.flat_after (x := fun a => (A a).enters.2) (y := fun a => (A a).leaves.2)
      (r := link A) (f := fun a => (A a).enters.1.val)
      (link_sites A) (link_time hp) s fun a ha hb hc => of_not_not (h a ha hb hc)

theorem during.between (a : during A u w i) (b : during A u w j) (r : Ride A i k) (r' : Ride A k j) :
    during A u w k := by
  constructor
  · rcases Ride.order r' hp with e|e
    · rw [e]; exact b.1
    exact (hp _).le.trans (e.trans b.1)
  rcases Ride.order r hp with e|e
  · rw [← e]; exact a.2
  exact a.2.trans_le (e.trans (hp _).le)

end AH.Wick.Clock
