module

public import Pairing.MosaicCap
public import Pairing.MosaicStepSite
public import Pairing.StrongBulk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint measurement regions and a one-step margin for simultaneous path tests -/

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
local notation "π₂" => A.locate g o (4*w)
local notation "v₂" => A.vertex g o (4*w)

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "𝑎₄" => area π₂ d'
local notation "𝑤₄" => (Mesh L n (4*w))

omit [Fintype I] [NeZero L] [NeZero w] [AddCommGroup X] in
theorem area_mono {π : X → C} (hr : r ≤ k) : area π d r c ⊆ area π d k c :=
  fun _ hx => in_area.mpr ((in_area.mp hx).trans hr)

omit [Fintype I] [NeZero L] in
theorem area_live (h : 𝑤₄) (hd : Measure d') (r : ℕ) (c : C) :
    (𝑎₄ r c).Nonempty := by
  have he := A.inner g o h (center_covered g w (v₂ c))
  exact ⟨v₂ c,in_area.mpr (by rw [he,hd.self]; omega)⟩

omit [Fintype I] [NeZero L] [NeZero w] [AddCommGroup X] in
theorem area_sep {π : X → C} (hd : Measure d) (hs : farSet d r S)
    (i j : ↥S) (hi : i ≠ j) {x y : X}
    (hx : x ∈ area π d r i.val) (hy : y ∈ area π d r j.val) : 1 < d (π x) (π y) := by
  have h₁ := hs i.val i.property j.val j.property (fun he => hi (Subtype.ext he))
  have h₂ := hd.tri i.val (π x) j.val
  have h₃ := hd.tri (π x) (π y) j.val
  rw [hd.symm i.val (π x)] at h₂
  have h₄ := in_area.mp hx
  have h₅ := in_area.mp hy
  omega

omit [Fintype I] [NeZero L] [NeZero w] [AddCommGroup X] in
theorem regions_disjoint {π : X → C} (hd : Measure d) (hs : farSet d r S)
    (i j : ↥S) (hi : i ≠ j) : Disjoint (area π d r i.val) (area π d r j.val) :=
  disjoint_left.mpr fun _ hx hy => (area_sep hd hs i j hi hx hy).not_ge
    ((hd.self _).trans_le (Nat.zero_le _))

omit [Fintype I] [NeZero w] in
theorem regions_apart (h : 𝑤₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hs : farSet d' r S) : Collection.apart δ (fun a : ↥S => 𝑎₄ r a.val) := by
  intro i j x hx y hy he
  exact Classical.byContradiction fun hne => (area_sep hd hs i j hne hx hy).not_ge
    ((hi ..).trans (A.step g o h x y he))

end Atlas

end AH.Mosaic
