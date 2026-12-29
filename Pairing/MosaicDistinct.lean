module

public import Pairing.MosaicScatter
public import Pairing.MosaicSpread
public import Pairing.PickMany
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A translated density test meets at most one of the separated sampling cells -/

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

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

open Collection

omit [Fintype I] in
theorem separated_points (h : 𝑮₅) (hs : farSet d r S) :
    distinctCells G w (fun i : ↥S => 𝑎₅ r i.val) := by
  intro x a b y hy hv z hz hw
  have h₁ := (A.measure.tri _ _ _).trans (Nat.add_le_add
    (A.oneBox G o h (fun _ _ => le_rfl) hv) (in_area.mp hy))
  have h₂ := (A.measure.tri _ _ _).trans (Nat.add_le_add
    (A.oneBox G o h (fun _ _ => le_rfl) hw) (in_area.mp hz))
  by_contra he
  have hh := hs _ a.property _ b.property (fun h => he (Subtype.ext h))
  have ht := (A.measure.tri _ _ _).trans (Nat.add_le_add
    ((A.measure.symm ..).trans_le h₁) h₂)
  omega

omit [NeZero w] [Fintype I] [Fintype X] [AddCommGroup X] in
theorem smaller_disk (hr : r ≤ B) (hs : farSet d B S) : farSet d r S := by
  intro x hx y hy he
  have := hs x hx y hy he
  omega

end Atlas

end AH.Mosaic
