module

public import Pairing.RideFoundation
public import Pairing.RideBoard

/-! # Canonical move sets and the label of a single closed rider -/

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

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}
local notation "𝝯" => (Tally δ S D T L v S₀)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}

variable {j₁ : κ}

def satchel (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n))
    (z : X) : Finset (Block X I n) :=
  univ.filter fun P => Pulse.moves P ∧ startsIn S₀ P ∧ assignedTo δ S D T L v P z

theorem Tally.satchel_eq {G₁ : Finset (Block X I n)} (ht : 𝝯 z G₁) :
    satchel δ S D T L v S₀ z = G₁ := by
  ext P'
  simp only [satchel,mem_filter,mem_univ,true_and,ht P']

structure Boarded (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v v₁ v₂ : Fin (side n)) (S₁ S₂ : Finset (Coord n))
    (t U μ β : ℝ) (α : κ → X) (γ : Ω → X) (p₀ : Bool → X) (r : κ ≃ Ω)
    (j₁ : κ) (z : X) : Prop where
  midway : itinerary δ S D T L v₁ v (α j₁) z
  arriving : itinerary δ S D T L v₁ v₂ (α j₁) (γ (r j₁))
  early : IsPort δ S D T L t U μ β (pinSlot X I v₁,α j₁)
  late : IsPort δ S D T L t U μ β (pinSlot X I v₂,γ (r j₁))
  marked : ∀ parts : κ → Finset (Block X I n),
    parts j₁ = satchel δ S D T L v (joinedBand S₁ S₂) z →
    Inked δ S D T L v v₁ v₂ z (rider
      (terminals I α γ p₀ (pinSlot X I v₁) (pinSlot X I v) (pinSlot X I v₂))
      (Fibre.line r (fun _ => none)) parts j₁)

local notation "𝞬" => (satchel δ S D T L v (joinedBand S₁ S₂))
local notation "𝞭" => (Tally δ S D T L v (joinedBand S₁ S₂))

theorem satchel_correct : 𝞭 z (𝞬 z) := by
  intro P'
  simp only [satchel,mem_filter,mem_univ,true_and]

end AH.Census.Group
