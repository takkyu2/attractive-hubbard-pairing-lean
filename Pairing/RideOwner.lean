module

public import Pairing.RidePermit

/-! # A single middle site identifies each occupied pin even on overlapping displays -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝚" => (finePins I T)

def assignedTo (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (P : Block X I n) (z : X) :=
  let A := tableau δ S D T L
  ∃ i j, seedAt A (pinSlot X I v) z i ∧ sameRide A i j ∧ A j = P

def labelledAt (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (σ₀ : Node X I (side n)) (z : X) :=
  ∃ P, assignedTo δ S D T L v P z ∧ P.leaves = σ₀

local notation "𝝖" => (assignedTo δ S D T L v)
local notation "𝝗" => (labelledAt δ S D T L v)

theorem labelledAt.unique (hx : 𝝗 σ₀ x) (hy : 𝝗 σ₀ y) : x = y := by
  obtain ⟨_,⟨i,j,hi,hj,rfl⟩,he⟩ := hx
  obtain ⟨_,⟨k,l,hk,hl,rfl⟩,hf⟩ := hy
  obtain rfl := (𝒰).leaves_inj (he.trans hf.symm)
  exact itinerary.fixed (δ := δ) (S := S) (D := D) (T := T) (L := L) (u := v)
    ⟨i,k,hi,hk,sameRide.trans 𝒰 hj hl.symm⟩

theorem assignedTo.unique (hx : 𝝖 P x) (hy : 𝝖 P y) : x = y :=
  labelledAt.unique (δ := δ) (S := S) (D := D) (T := T) (L := L) (v := v)
    (σ₀ := P.leaves) ⟨P,hx,rfl⟩ ⟨P,hy,rfl⟩

theorem labelledAt.occupied (hx : 𝝗 σ₀ x) : atPin 𝝚 σ₀.1 σ₀.2 true := by
  obtain ⟨P,⟨i,j,hi,hj,rfl⟩,rfl⟩ := hx
  have hv := (Placed.live_pins (tableau_valid j)).2
  rw [← hj.mark 𝒰,hi.live] at hv
  exact hv

end AH.Census.Group
