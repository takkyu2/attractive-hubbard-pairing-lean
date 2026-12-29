module

public import Pairing.RideFoundation
public import Pairing.RideCounted
public import Pairing.RideReturn
public import Pairing.ClockBits

/-! # A locally recorded path is exactly the rider of any globally indexed closed line -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝙺" => (q₀ j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝛" => (pinSlot X I v₁)
local notation "𝝜" => (pinSlot X I v₂)
local notation "𝝞" => (pinSlot X I v)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞕" => (F₇.both d₁ d₂ j₀)
local notation "𝞙" => (Passage.valid δ (fun _ _ _ => True) (fun _ _ _ => True))
local notation "𝞛" => (Inked δ S D T L v v₁ v₂ 𝙺)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}
local notation "𝞨" => (terminals I α γ p₀ 𝝛 𝝞 𝝜)
local notation "𝞩" => (Fibre.line r (fun _ => none))
local notation "𝞪" => (rider 𝞨 𝞩 parts r₁)
local notation "𝞫" => (Tally δ S D T L v (joinedBand S₁ S₂) 𝙺)

include g₂ g₃ e₁ e₂

theorem Fleet.traced (hx : α r₁ = 𝞑) (hy : γ (r r₁) = 𝞓) (hp : parts r₁ = 𝞕) :
    Follows S₁ S₂ δ (α r₁) 𝞔 𝞪 := by
  apply written.follows (a := scanDial e₉ S₁ T 0 0 h) (a' := scanDial e₉ S₂ T 0 0 h)
    (T' := T) (t := 0) (β := 0) (P := fun _ _ _ => True) (P' := fun _ _ _ => True)
    ?_ ?_ g₂.ribbon g₃.ribbon e₁ e₂
  · rw [hx,hp]
    exact F₇.writes g₂ g₃
  change 𝞙 (α r₁) (γ (r r₁)) p₀ none _
  rw [hx,hy]
  exact F₇.original g₂ g₃

include hW in
theorem Fleet.labelled (hx : α r₁ = 𝞑) (hy : γ (r r₁) = 𝞓) (hp : parts r₁ = 𝞕)
    (ht : T v₂ = none) :
    𝞫 (parts r₁) ∧ 𝞛 𝞪 := by
  have hh := F₇.traced (p₀ := p₀) g₂ g₃ e₁ e₂ hx hy hp
  rw [hx] at hh
  exact ⟨by rw [hp]; exact F₇.counted hW g₂ g₃,F₇.reinsert hW g₂ g₃ e₁ e₂ hh ht⟩

end AH.Census.Group
