module

public import Pairing.RideOwner

/-! # Erasing the recorded pins of a selected set of middle sites -/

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

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝗" => (labelledAt δ S D T L v)
local notation "𝝚" => (finePins I T)
local notation "𝝝" => (pinSlot X I u)
local notation "𝝟" => (𝝗 (𝝝,x))
local notation "𝝡" => (atPin 𝝚 𝝝 x)

def mute (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v v₁ v₂ : Fin (side n)) (E : Finset X)
    (σ₀ : Node X I (side n)) : ℝ :=
  if pinSlot X I v₁ ≤ σ₀.1 ∧ σ₀.1 ≤ pinSlot X I v₂ ∧
    ∃ z ∈ E, labelledAt δ S D T L v σ₀ z then 0 else Pulse.traceBits I T σ₀

local notation "𝝘" => (mute δ S D T L v v₁ v₂ E)
local notation "𝝠" => (𝝘 (𝝝,x))

theorem mute.physical : Pulse.physical I T 𝝘 := by
  intro t x' p' hp
  rw [mute]
  split
  · exact .inl rfl
  exact (Pulse.pinned_trace (I := I) (T := T)).physical _ _ _ hp

theorem mute.at_pin (hu : v₁ ≤ u) (hv : u ≤ v₂) (hp : 𝝡 p) :
    𝝠 ≠ 0 ↔ p = true ∧ ¬∃ z ∈ E, 𝝟 z := by
  rw [mute]
  have hl := (pins_strict X I).monotone hu
  have hr := (pins_strict X I).monotone hv
  simp only [hl,hr,true_and,← Pulse.pinned_trace _ _ _ hp]
  cases p <;> simp [bit]

end AH.Census.Group
