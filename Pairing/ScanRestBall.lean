module

public import Pairing.ScanMirror
public import Pairing.ScanBall
public import Pairing.RideSignals
import Mathlib.Tactic.Linarith

/-! # Residual trajectories reflect every charged site in a scan window -/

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
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))
local notation "𝞐" => (D ∘ d₂)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝘅" => (deepSite δ Y₁)

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}

variable {chosen : Finset ι}

local notation "𝗻" => (IsPort δ S D T L t U μ β)
local notation "🔺" => (guardStock δ S D T L t U μ β)

variable {T₀ : Record X (side n)} {ψ : Strip X I (side n) → ℝ}
local notation "🟩" => (pinSlot X I a₁)
local notation "🟨" => (pinSlot X I a₂)
local notation "🟪" => (Cleared δ S D T L)
local notation "🟢" => (fun y => y = a₁ ∨ y = a₂ ∨ y = v₁ ∨ y = v ∨ y = v₂)
local notation "🟡" => (fun y => y = v₁ ∨ y = v ∨ y = v₂)

variable {U₀ : RawKey X n}

variable {M₁ : RouteMenu (D ∘ d₁) (D ∘ d₂) X X X} [Nonempty X]
    {G₀ : Finset X} {D₁ σ : ℝ} {T' : Record X (side n)}
local notation "𝞰₁" => (RouteMenu.issued M₁ G M σ D₁ H η)
local notation "𝞰₂" => (selectPins 𝚊 𝞐 δ T' 𝞰₁ G₀)
local notation "𝞰₃" => (rawList 𝚊 𝞐 δ p₀ 𝞰₂ none T)
local notation "𝞰₄" => (F₇.chosenRows v₁ v₂ d₁ d₂ 𝞰₃)
local notation "𝞰₅" => (Finset.image q₀ 𝞰₄)
local notation "𝞰₆" => (selectRaw 𝚊 𝞐 δ p₀ T' 𝞰₁ G₀ none T)
local notation "𝞰₇" => (reachSize σ D₁ H)
local notation "𝞰₈" => (MenuTimes M₁ σ D₁)

variable {Zone : X → Prop}
local notation "𝞱₁" => (keyFlux I v₁ v₂ U₀)
local notation "𝞱₂" => (traceBits I (Prod.snd (Prod.snd U₀)))
local notation "𝞱₃" => (fixedMoves δ T₀ 🟩 🟨 𝞱₁ Zone)
local notation "𝞲₀" => (mute δ S D T L v v₁ v₂ 𝞰₅)
local notation "𝞲₁" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝞰₅)

local notation "𝞲₄" => (MirrorsAt δ T 𝞲₀ 𝞱₂ 𝞲₁ 𝞱₃)
local notation "𝞲₅" => (Fleet.rest q₀ 𝞰₅)
local notation "𝞲₆" => (Fleet.place F₇ v₁ ∘ 𝞲₅)
local notation "𝞲₇" => (Fleet.place F₇ v ∘ 𝞲₅)
local notation "𝞲₈" => ((fun j => Fleet.words F₇ j ∘ d₁) ∘ 𝞲₅)
local notation "𝞲₉" => ((fun j => Fleet.words F₇ j ∘ d₂) ∘ 𝞲₅)
local notation "𝞳₀" => (fun y => inBox G 𝞰₇ (y-z))
local notation "𝞳₁" => (Road δ T₀ 𝚊 𝞱₂ 𝞱₃ Zone)
local notation "𝞳₂" => (Road δ T₀ 𝞐 𝞱₂ 𝞱₃ Zone)
local notation "𝞳₃" => (Traffic.reflects 𝞳₁ δ (first 𝚊) 𝞳₀ 𝞲₆ 𝞲₈)
local notation "𝞳₄" => (Traffic.reflects 𝞳₂ δ (first 𝞐) 𝞳₀ 𝞲₇ 𝞲₉)
local notation "𝞳₅" => (𝞰₇+𝞰₇+(𝞰₇+1+1))

include hW g₂ g₃ e₁ e₂
theorem Fleet.rest_ball [Nonempty V] (hi : Injective q₀) (hy : Y₁ ⊆ Y)
    (hn : T v₂ = none) (hp : ∀ y, 🟡 y → (fun y => ∀ z ∈ Y₁, 𝗻 (pinSlot X I y,z)) y)
    (he : 𝞰₆ = U₀) (hT : sameClock T T₀) (hT' : sameClock T T') (ht : 𝞰₈)
    (hc : ∀ y ∈ Y₁, ∀ τ, 🟩 < τ → τ ≤ 🟨 → (τ,y) ∈ Pulse.covered 🔺)
    (hl : ∀ y ∈ Y₁, ∀ w, 🟢 w → 🟪 w y)
    (hr : 0 ≤ 𝞰₇) (hz : ∀ y, 𝞳₀ y → Zone y)
    (h₀ : ∀ y, inBox G 𝞳₅ (y-z) → 𝘅 y) : 𝞳₃ ∧ 𝞳₄ := by
  have hx (x) (h : 𝞳₀ x) : 𝘅 x := h₀ _ (h.mono G (by linarith only [hr]))
  have hm (x) (h : 𝞳₀ x) : 𝞲₄ x := by
    apply F₇.mirror_at (Y₀ := fun y => inBox G (𝞰₇+1+1) (y-z)) hW g₂ g₃ e₁ e₂ hi hy
      hn hp he hT hT' ht ?_ ?_ hc hl
    · exact fun y hh u hu => h₀ _ (hu.join G hh le_rfl)
    · exact fun y ha u hb => box_step (box_step h ha) hb
    exact fun y hh => h₀ _ (hh.mono G (le_add_of_nonneg_left (add_nonneg hr hr)))
  exact ⟨mirror_road hT hm (F₇.signals g₂ hW subset_union_left hx hy le_rfl g₃.order hz).2,
    mirror_road hT hm (F₇.signals g₃ hW subset_union_right hx hy g₂.order le_rfl hz).2⟩

end AH.Census.Group
