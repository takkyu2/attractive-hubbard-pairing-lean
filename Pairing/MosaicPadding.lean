module

public import Pairing.MosaicCover
public import Pairing.ParcelPhysical
public import Pairing.BandDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical padding for all local erasures on the periodic grid -/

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

omit [Fintype X] [NeZero w] in
theorem small_touch (e : Arc X I) (ht : Census.touches δ y e) (hs : separation G x y ≤ a+1) :
    separation G x (dst δ e) ≤ a+2 ∧ separation G x (src δ e) ≤ a+2 := by
  have hn : neighbors δ (src δ e) (dst δ e) :=
    Or.inr ⟨.inl e,Or.inl ⟨rfl,rfl⟩⟩
  rcases ht with ht|ht
  · rw [ht] at hs
    exact ⟨hs.trans (Nat.le_succ _),(space_lip G _ _ _ hn).trans (Nat.add_le_add_right hs 1)⟩
  rw [ht] at hs
  exact ⟨(space_lip G _ _ _ hn.flip).trans (Nat.add_le_add_right hs 1),hs.trans (Nat.le_succ _)⟩

omit [NeZero w] in
theorem room (h : 𝑮₅) (ha : a+2 ≤ 4*w) (hr : r+1 ≤ k) (c : C) :
    padding (Parcel.home (𝑎₅ k c)) δ (fun _ => ()) () (𝑎₅ r c) a := by
  intro x hx
  refine ⟨separation G x,space_lip G x,separation_self G x,fun y hy => ?_⟩
  have he (z : X) (hz : separation G x z ≤ a+2) : z ∈ 𝑎₅ k c := by
    refine area_mono hr (A.extend G o h A.measure (fun _ _ => le_rfl) hx ?_)
    rw [Nat.one_mul]
    exact Nat.cast_le.mpr (hz.trans ha)
  refine ⟨⟨y,he y (hy.trans (Nat.le_succ _))⟩,rfl,rfl,fun e ht => ?_⟩
  obtain ⟨hh,hg⟩ := small_touch G e (y := y) ht hy
  exact ⟨⟨⟨_,he _ hh⟩,rfl,rfl⟩,⟨⟨_,he _ hg⟩,rfl,rfl⟩⟩

omit [NeZero w] [Fintype I] [Fintype X] [AddCommGroup X] in
theorem home_width {Y : Finset X} (hy : Y.card ≤ k) :
    Census.Group.width (fun _ : ↥Y => ()) k :=
  fun _ => (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_coe]; exact hy)

end Atlas

end AH.Mosaic
