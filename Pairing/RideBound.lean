module

public import Pairing.RideOrder

/-! # Continuing an occupied component up to either section or a first exit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def during (A : σ → Placed n X) (u w : Fin (n+1)) (i : σ) :=
  (A i).enters.1 ≤ w ∧ u < (A i).leaves.1

def enclosed (A : σ → Placed n X) (u w : Fin (n+1)) (Z : Finset X) (i : σ) :=
  ∀ j, sameRide A i j → during A u w j → (A j).enters.2 ∈ Z ∧ (A j).leaves.2 ∈ Z

def filled (L : SqR (Grid n X)) (A : σ → Placed n X) (u w : Fin (n+1)) (Z : Finset X) :=
  ∀ v x, u < v → v ≤ w → x ∈ Z → (v,x) ∈ Set.range (position L A)

variable (g : Tiled R L A) (hp : Progress A) (hf : filled L A u w Z)
  (hi : (A i).live = true) (h : enclosed A u w Z i)
include g hp hf hi h

theorem enclosed.next (hj : sameRide A i j) (hu : u < (A j).leaves.1)
    (hw : (A j).leaves.1 < w) : ∃ k, link A j k ∧ sameRide A i k := by
  have hx := (h j hj ⟨(hp j).le.trans hw.le,hu⟩).2
  have hl := (Placed.live_pins (g.valid j)).2
  rw [← sameRide.mark g hj,hi] at hl
  let z : Fin (n+1) := ⟨(A j).leaves.1.val+1,by omega⟩
  have hz : (A j).leaves.1 < z := Nat.lt_succ_self _
  have hw' : z ≤ w := hw
  obtain ⟨k,hk,_⟩ := g.next_pin hl (u := z) rfl (hf z _ (hu.trans hz) hw' hx)
  have hh : link A j k := hk.symm
  exact ⟨k,hh,sameRide.trans g hj (.inl (.single hh))⟩

theorem enclosed.prev (hj : sameRide A i j) (hu : u < (A j).enters.1)
    (hw : (A j).enters.1 ≤ w) : ∃ k, link A k j ∧ sameRide A i k := by
  have hx := (h j hj ⟨hw,hu.trans (hp j)⟩).1
  have hl := (Placed.live_pins (g.valid j)).1
  rw [← sameRide.mark g hj,hi] at hl
  obtain ⟨k,hk,_⟩ := g.prev_pin hl (hf _ _ hu hw hx)
  have hh : link A k j := hk
  exact ⟨k,hh,sameRide.trans g hj (.inr (.single hh))⟩

end AH.Wick.Clock
