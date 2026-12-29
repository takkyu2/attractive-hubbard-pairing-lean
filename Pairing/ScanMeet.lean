module

public import Pairing.ScanShown

/-! # A true pin on the footprint of one path cannot be owned by another path -/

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

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚑" => (fun j => site δ 𝚋 (𝚎 j) (𝚐 j))
local notation "𝚓" => (𝚑 j₀)
local notation "𝚒" => (subslots d₁ (assignedTimes F₇.times j₀))

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}

include g₁
theorem Fleet.along_position (ha : atPosition 𝚊 𝚓 u x)
    (hh : F₇.place u i₁ = x) : j₀ = i₁ := by
  obtain ⟨b,a,hl,rfl,k,hk,rfl⟩ := ha
  have hv := g₁.ribbon.where_in (i := b) hl
  rw [F₇.bin_place g₁ hl] at hh
  obtain ⟨l,h,h'⟩ := spot_in (x := 𝚎 i₁) (δ := δ) g₁.ribbon
    (subslots d₁ (assignedTimes F₇.times i₁)) hv.1 hv.2
  exact of_not_not fun hn =>
    (F₇.free g₁ hn).several (rank_first g₁.ribbon) hk h (hh.symm.trans h')

theorem Fleet.at_position (hu : Wire.zIndex n u ∈ S₁) (hh : F₇.place u j₀ = x) :
    atPosition 𝚊 𝚓 u x := by
  subst x
  have ht := hu
  obtain ⟨b,a,ha,rfl⟩ := g₁.ribbon.member ht
  rw [F₇.bin_place g₁ ha]
  exact atPosition_location g₁.ribbon 𝚒 hu

end AH.Census.Group
