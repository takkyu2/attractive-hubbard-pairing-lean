module

public import Pairing.RideConvene

/-! # One punctured electron record shared by all the selected labels -/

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
local notation "𝝛" => (pinSlot X I v₁)
local notation "𝝜" => (pinSlot X I v₂)
local notation "𝝞" => (pinSlot X I v)

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}
local notation "𝞏" => (IsPort δ S D T L t U μ β)

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}
local notation "𝞠" => (D ∘ d₁)
local notation "𝞡" => (D ∘ d₂)
local notation "𝞢" => (Within X I S₁ 𝝛 𝝞)
local notation "𝞣" => (Within X I S₂ 𝝞 𝝜)

variable {j₁ : κ}
local notation "𝞮" => (Boarded δ S D T L v v₁ v₂ S₁ S₂ t U μ β α γ p₀ r)

variable {z₇ : κ → X}

structure Convoy (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v v₁ v₂ : Fin (side n))
    (d₁ : V → B) (d₂ : V' → B) (S₁ S₂ : Finset (Coord n))
    (t U μ β : ℝ) (α : κ → X) (γ : Ω → X) (p₀ : Bool → X) (r : κ ≃ Ω) where
  atMid : κ ↪ X
  labels : ∀ j, Boarded δ S D T L v v₁ v₂ S₁ S₂ t U μ β α γ p₀ r j (atMid j)
  ports : Socket κ Ω (Strip X I (side n))
  geom : Strips T (D ∘ d₁) (D ∘ d₂) S₁ S₂ L (pinSlot X I v₁) (pinSlot X I v)
    (pinSlot X I v₂) α γ p₀ ports
  fixed : Fixed δ T t U μ β (guardStock δ S D T L t U μ β)
    (staticPool δ S D T L v (joinedBand S₁ S₂) (univ.image atMid)) ports L
  initial : InitialLaw (guardStock δ S D T L t U μ β)
    (staticPool δ S D T L v (joinedBand S₁ S₂) (univ.image atMid)) ports
    (mute δ S D T L v v₁ v₂ (univ.image atMid))

local notation "𝞵" => (Convoy δ S D T L v v₁ v₂ d₁ d₂ S₁ S₂ t U μ β α γ p₀ r)

theorem Convoy.gather (r₀ : Ribbon S D L) (h₁ : Ribbon S₁ 𝞠 L) (h₂ : Ribbon S₂ 𝞡 L)
    (e₁ : 𝞢) (e₂ : 𝞣) (a₁ : twoBins 𝞠) (a₂ : twoBins 𝞡)
    (hx : Function.Injective α) (hh : ∀ j, 𝞮 j (z₇ j)) (hp : ∀ b, 𝞏 (𝝞,p₀ b)) :
    Nonempty 𝞵 := by
  let f : κ ↪ X := ⟨z₇,(Boarded.distinct hx hh).1⟩
  obtain ⟨g,hg,he,hi⟩ := Boarded.convene (ρ := f) r₀ h₁ h₂ e₁ e₂ a₁ a₂ hx hh hp
  exact ⟨⟨f,hh,g,hg,he,hi⟩⟩

end AH.Census.Group
