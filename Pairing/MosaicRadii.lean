module

public import Pairing.MosaicRim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Macroscopic center separation pays for the full fog radius on each rim -/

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

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}
local notation "𝕹₈" => (fun i : ↥S => 𝑎₅ B (Subtype.val i))
local notation "𝖁₈" => (fun i : ↥S => rimLabels δ m' k' d₀ r₀ (𝕹₈ i))

omit [Fintype I] [Fintype X] [NeZero w] [AddCommGroup X] in
theorem spread_gap (hp : ∀ i, 0 < u i) (hs : Veil.spread d (B+10) u)
    (i j : ↥S) (he : i ≠ j) :
    B+1+(B+1)+9*(u i+u j) < d i.val j.val := by
  have hu := Nat.le_mul_of_pos_right B (hp i)
  have hv := Nat.le_mul_of_pos_right B (hp j)
  have ha := hp i
  have hb := hp j
  have ht := hs _ _ he
  rw [Nat.add_mul,Nat.add_mul] at ht
  omega

omit [Fintype I] [Fintype X] [NeZero w] [AddCommGroup X] in
theorem spread_disks (hp : ∀ i, 0 < u i) (hs : Veil.spread d (B+10) u) :
    farSet d B S := by
  intro x hx y hy he
  exact lt_of_le_of_lt (Nat.le_add_right _ _)
    (spread_gap hp hs ⟨x,hx⟩ ⟨y,hy⟩ (fun heq => he (congrArg Subtype.val heq)))

omit [NeZero w] in
theorem rim_spaced (h : 𝑮₅) (hp : ∀ i, 0 < u i) (hs : Veil.spread d (B+10) u) :
    Beacon.spaced G 𝖁₈ u := by
  intro i j he x hx y hy
  have hx' := A.rim_near o G h hx
  have hy' := A.rim_near o G h hy
  have hz := A.cell_distance o G h x.2 y.2
  have hd := spread_gap hp hs i j he
  have h₁ := A.measure.tri i.val (𝜋₅ x.2) j.val
  have h₂ := A.measure.tri (𝜋₅ x.2) (𝜋₅ y.2) j.val
  rw [A.measure.symm i.val (𝜋₅ x.2)] at h₁
  unfold Beacon.length
  omega

end Atlas

end AH.Mosaic
