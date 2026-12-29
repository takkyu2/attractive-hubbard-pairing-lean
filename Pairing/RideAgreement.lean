module

public import Pairing.PulseRetrieve
public import Pairing.RideLabel
public import Pairing.RideTicket

/-! # Original trips read from any covering scan and transcribed by arbitrary valid dials -/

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
local notation "𝙶" => (F₇.words j₀)
local notation "𝙺" => (q₀ j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚗" => (𝙶 ∘ d₁)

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
local notation "𝞐" => (D ∘ d₂)
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞒" => (F₇.place v j₀)
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞖" => (𝙶 ∘ d₂)
local notation "𝞙" => (Passage.valid δ (fun _ _ _ => True) (fun _ _ _ => True))
local notation "𝞛" => (Inked δ S D T L v v₁ v₂ 𝙺)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}
local notation "𝞨" => (terminals I α γ p₀ 𝝛 𝝞 𝝜)
local notation "𝞩" => (Fibre.line r (fun _ => none))
local notation "𝞪" => (rider 𝞨 𝞩 parts r₁)

local notation "ℛ₁" => (satchel δ S D T L v S₁)

def actualTrip (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (d₁ : V → B) (d₂ : W₀ → B)
    (S₁ S₂ : Finset (Coord n)) (z : X) : Trip X V W₀ I :=
  (z,z,retrieved δ (D ∘ d₁) (satchel δ S D T L v S₁ z),
    retrieved δ (D ∘ d₂) (satchel δ S D T L v S₂ z))

include hW

include g₁ in
theorem Fleet.retrieved (hs : Simple δ) :
    Passage.retrieved δ 𝚊 (ℛ₁ 𝙺) = 𝚗 := by
  rw [(F₇.tally (j₀:=j₀) g₁ hW).satchel_eq]
  exact (F₇.copied (j₀:=j₀) (t:=0) (β:=0) g₁).retrieved hs

include g₂ g₃

theorem Fleet.actual (hm : MidClock ω D v) (hs : Simple δ) :
    Sigma.fst 𝞔 = actualTrip δ S D T L v d₁ d₂ S₁ S₂ 𝙺 := by
  change (𝞒,𝞒,𝚗,𝞖) = _
  rw [actualTrip,F₇.home hm,F₇.retrieved g₂ hW hs,F₇.retrieved g₃ hW hs]

include e₁ e₂

theorem Fleet.registered {J' : Type} [Nonempty J] [Nonempty J']
    {a₀ : Dial n X J} {a₀' : Dial n X J'}
    (hx : α r₁ = 𝞑) (hy : γ (r r₁) = 𝞓)
    (hp : written a₀ a₀' 𝚊 𝞐 δ T S₁ S₂ t β (α r₁) 𝞔 (parts r₁))
    (ht : T v₂ = none) : 𝞛 𝞪 := by
  have hv : 𝞙 (α r₁) (γ (𝞩 r₁).y) p₀ (𝞩 r₁).s (Sigma.fst 𝞔) := by
    change 𝞙 (α r₁) (γ (r r₁)) p₀ none _
    rw [hx,hy]
    exact F₇.original g₂ g₃
  have hh : Follows S₁ S₂ δ (α r₁) 𝞔 𝞪 :=
    written.follows hp hv g₂.ribbon g₃.ribbon e₁ e₂
  rw [hx] at hh
  exact F₇.reinsert hW g₂ g₃ e₁ e₂ hh ht

end AH.Census.Group
