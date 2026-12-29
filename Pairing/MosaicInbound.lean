module

public import Pairing.MosaicLink
public import Pairing.MosaicArrival
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting starting marks by an actual terminal test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Census.Group Records Sweep Census.Face
variable {L' : ℕ}

def inbound {B V W P Q : Type} [Fintype V] [Fintype W] (G : Spectral.Grid δ L) (f : C → X) (w : ℕ)
    [NeZero w] (S : Finset (AH.Coord n)) (D : B → Bin n) (L' : ℕ)
    (u v z : Fin (AH.side n)) (Y W' : C → Finset X)
    (ω : Heat.Windows V W P Q B) (R : ℝ) (T : Record X (AH.side n)) (c : C) :=
  let e := Parcel.home (W' c)
  let F := fun _ : ↥(W' c) => ()
  let test := fun x => readWord e δ F () S D T L' u v z x
  (stock G T z w (f c)).filter fun x =>
    confined e I F () S D L' u v z (Y c) x T ∧
    shortTrip (fun j => (D (ω.first j)).first) R (test x ∘ ω.first) ∧
    shortTrip (fun j => (D (ω.second j)).first) R (test x ∘ ω.second)

def rideEnd {B : Type} [Fintype B] (δ : I → X) (S : Finset (AH.Coord n)) (D : B → Bin n)
    (L' : ℕ) (u v : Fin (AH.side n)) (T : Record X (AH.side n)) (x : X) :=
  if h : ∃ y, itinerary δ S D T L' u v x y then h.choose else x

def admitted {B : Type} [Fintype B] (δ : I → X) (S : Finset (AH.Coord n)) (D : B → Bin n)
    (L' : ℕ) (u v : Fin (AH.side n)) (π : X → C)
    (Y : Record X (AH.side n) → C → Finset X) (T : Record X (AH.side n)) (x : X) :=
  let y := rideEnd δ S D L' u v T x
  itinerary δ S D T L' u v x y ∧ y ∈ Y T (π y)

theorem ride_end {B : Type} [Fintype B] {S : Finset (AH.Coord n)} {D : B → Bin n}
    {u v : Fin (AH.side n)} {T : Record X (AH.side n)}
    (h : itinerary δ S D T L' u v x y) :
    rideEnd δ S D L' u v T x = y := by
  unfold rideEnd
  split
  · rename_i he
    exact he.choose_spec.unique h
  rename_i he
  exact (he ⟨y,h⟩).elim

end Atlas

end AH.Mosaic
