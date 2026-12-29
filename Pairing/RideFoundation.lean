module

public import Pairing.RideObserved

/-! # Joint construction of the port geometry, fixed laws and erased-field balance -/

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
local notation "t₀" => pinSlot X I

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝛" => (pinSlot X I v₁)
local notation "𝝜" => (pinSlot X I v₂)
local notation "𝝞" => (pinSlot X I v)

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}
local notation "𝝪" => (univ.image ρ)
local notation "𝝫" => (mute δ S D T L v v₁ v₂ 𝝪)
local notation "𝝭" => (Inked δ S D T L v v₁ v₂)

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}
local notation "𝝷" => (Fibre.line r (fun _ => none))

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}
local notation "𝞎" => (terminals I α γ p₀ (t₀ v₁) (t₀ v) (t₀ v₂))
local notation "𝞏" => (IsPort δ S D T L t U μ β)

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}
local notation "𝞠" => (D ∘ d₁)
local notation "𝞡" => (D ∘ d₂)
local notation "𝞢" => (Within X I S₁ 𝝛 𝝞)
local notation "𝞣" => (Within X I S₂ 𝝞 𝝜)
local notation "𝞤" => (Strips T 𝞠 𝞡 S₁ S₂ L 𝝛 𝝞 𝝜 α γ p₀)
def joinedBand (S₁ S₂ : Finset (Coord n)) := S₁ ∪ S₂

local notation "𝞥" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝝪)
local notation "𝞦" => (Fixed δ T t U μ β 𝝾 𝞥)
local notation "𝞧" => (InitialLaw 𝝾 𝞥)

theorem IsPort.foundation (r₀ : Ribbon S D L) (h₁ : Ribbon S₁ 𝞠 L) (h₂ : Ribbon S₂ 𝞡 L)
    (e₁ : 𝞢) (e₂ : 𝞣) (a₁ : twoBins 𝞠) (a₂ : twoBins 𝞡)
    (hx : Function.Injective α) (hy : Function.Injective γ) (hp : AllPorts 𝞎 𝞏)
    (ht : ∀ j, Tally δ S D T L v (S₁ ∪ S₂) (ρ j) (parts j))
    (hi : ∀ j, 𝝭 (ρ j) (rider 𝞎 𝝷 parts j)) :
    ∃ C' : Socket κ Ω (Strip X I (side n)), 𝞤 C' ∧ 𝞦 C' L ∧ 𝞧 C' 𝝫 := by
  obtain ⟨C',hh,ha⟩ := IsPort.select hp
  exact ⟨C',⟨h₁,h₂,e₁,e₂,a₁,a₂,IsPort.seen r₀ hp,hh,hx,hy⟩,guardStock.fixed ha,
    guardStock.initial ht hi hh⟩

end AH.Census.Group
