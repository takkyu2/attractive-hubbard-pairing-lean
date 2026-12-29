module

public import Pairing.ScreenApply

/-! # Ordered pairs of physical probes tested around a cell -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Sweep

def passZone {X C : Type} {m : ℕ} (Z : Finset (Beacon.Label m X))
    (ρ : C → C → ℕ) (loc : Beacon.Label m X → C) (r : ℕ)
    (ans : Beacon.Bond m X → Prop) (c : C) :=
  ∀ z ∈ Z, ρ (loc z) c ≤ r → ∀ y, ans (z,y)

end AH.Mosaic
