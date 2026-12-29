module

public import Pairing.MosaicPadding
public import Pairing.SlabWidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diameter and time width for measurement labels in a physical cell disk -/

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
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

def widthBound (d w r : ℕ) := d * ((2*(r+r)+4)*(4*w))

omit [Fintype X] [NeZero w] in
theorem close_cost (h : inBox G k (y-x)) : separation G x y ≤ 𝑑₄*k := by
  have hm := (close_iff G x x y k).mp h
  unfold separation
  apply le_trans (sum_le_sum (g := fun _ => k) ?_)
  · rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id]
  intro i _
  obtain ⟨b,hb,hb'⟩ := hm i
  simp only [Cell.coord,sub_self,map_zero,Pi.zero_apply,sub_zero] at hb
  change Spectral.dist (G.lay.symm (y-x) i) ≤ k
  rw [← hb]
  exact (int_dist _).trans hb'

omit [NeZero w] in
theorem diameter (h : 𝑮₅) (hx : x ∈ 𝑎₅ r c) (hy : y ∈ 𝑎₅ r c) :
    separation G x y ≤ widthBound 𝑑₄ w r :=
  close_cost G (A.fine G o h ((A.measure.tri _ _ _).trans
    (Nat.add_le_add (in_area.mp hx) ((A.measure.symm ..).trans_le (in_area.mp hy)))) le_rfl)

omit [NeZero w] in
theorem sight (h : 𝑮₅) {n' m' k' D' : ℕ} {θ : ℝ} {t u v : Fin (AH.side n')}
    (he : AH.side n' = AH.side m'*k') (hk : 0 < k') (hl : t < v) (hr : v ≤ u)
    (hg : u.val = t.val + 2*short θ (AH.side n')) (hs : u.val + 2*Fintype.card X < AH.side n')
    (hw : widthBound 𝑑₄ w r + ((u.val+2*Fintype.card X)/k'-t.val/k') ≤ D') :
    Sight G (𝑎₅ r c) t u v θ (slab m' k' t.val (u.val+2*Fintype.card X) (𝑎₅ r c)) k' D' :=
  slab_sight he hk hl hr hg hs fun _ hx _ hy =>
    (Nat.add_le_add_right (A.diameter o G h hy hx) _).trans hw

end Atlas

end AH.Mosaic
