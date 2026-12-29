module

public import Pairing.RideTableau

/-! # Partial bijection between occupied marks of the merged observations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "ℛ" => finePins I T

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

def itinerary (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (u v : Fin (side n)) (x y : X) :=
  let A := tableau δ S D T L
  ∃ i j, seedAt A (pinSlot X I u) x i ∧ seedAt A (pinSlot X I v) y j ∧ sameRide A i j

local notation "𝓘" => itinerary δ S D T L

theorem itinerary.back (a : 𝓘 u v x y) : 𝓘 v u y x := by
  obtain ⟨i,j,hi,hj,he⟩ := a
  exact ⟨j,i,hj,hi,he.symm⟩

theorem itinerary.compose (a : 𝓘 u v x y) (b : 𝓘 v w y z) : 𝓘 u w x z := by
  obtain ⟨i,j,hi,hj,he⟩ := a
  obtain ⟨k,l,hk,hl,hf⟩ := b
  obtain rfl := seedAt.only 𝒰 hj hk
  exact ⟨i,l,hi,hl,sameRide.trans 𝒰 he hf⟩

theorem itinerary.fixed (a : 𝓘 u u x y) : x = y := by
  obtain ⟨i,j,hi,hj,he⟩ := a
  obtain rfl := he.coincide tableau_progress hi.1 hj.1
  exact hi.2.2.symm.trans hj.2.2

theorem itinerary.unique (a : 𝓘 u v x y) (b : 𝓘 u v x z) : y = z :=
  (a.back.compose b).fixed

theorem itinerary.origin (a : 𝓘 u v x z) (b : 𝓘 u v y z) : x = y :=
  a.back.unique b.back

theorem itinerary.started (a : 𝓘 u v x y) : onSpan ℛ (t₀ u) x := by
  obtain ⟨i,_,⟨ha,⟨s,he⟩,hx⟩,_⟩ := a
  have hv := tableau_valid i
  rw [across,he] at ha
  rw [he] at hv hx
  exact ⟨s,hv,hx,ha⟩

end AH.Census.Group
