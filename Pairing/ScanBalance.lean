module

public import Pairing.ScanMuted
public import Pairing.RideLabel
public import Pairing.PatchInitial

/-! # Initial balance for any selected finite set of labels from one local scan -/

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

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}

variable {chosen : Finset ι}
local notation "𝗣" => (chosen.image q₀)
local notation "𝗧" => (pinSlot X I v₁)
local notation "𝗨" => (pinSlot X I v₂)
local notation "𝗫" => (mute δ S D T L v v₁ v₂ 𝗣)

local notation "𝗴" => (fun j : ↥chosen => F₇.place v₁ (Subtype.val j))
local notation "𝗵" => (fun j : ↥chosen => F₇.place v₂ (Subtype.val j))
local notation "𝗶" => (fun j : ↥chosen => F₇.both d₁ d₂ (Subtype.val j))
local notation "𝗷" => (Equiv.refl (Subtype fun j => j ∈ chosen))
local notation "𝗸" => (Fibre.line 𝗷 (fun _ => none))
local notation "🔹" => (terminals I 𝗴 𝗵 p₀ 𝗧 (pinSlot X I v) 𝗨)
local notation "𝗻" => (IsPort δ S D T L t U μ β)
local notation "𝗼" => (AllPorts 🔹 𝗻)
local notation "🔺" => (guardStock δ S D T L t U μ β)
local notation "𝗿" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝗣)
local notation "𝘀" => (remainingFlux 𝗫 (Set.range 𝗴) (Set.range 𝗵) v₁ v₂)
local notation "𝘄" => (Tally δ S D T L v (joinedBand S₁ S₂))
local notation "🔻" => (Inked δ S D T L v v₁ v₂)

include hW g₂ g₃ e₁ e₂

theorem Fleet.initial_crew (hi : Injective q₀) (hn : T v₂ = none) (hp : 𝗼)
    (hs : s ∈ 🔺) : flowAt 𝗿 s = 𝘀 s := by
  let ρ : ↥chosen ↪ X := ⟨fun j => q₀ j.val, hi.comp Subtype.val_injective⟩
  have he : univ.image ρ = 𝗣 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j.val,j.property,rfl⟩
    intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,rfl⟩
  have ht (j : ↥chosen) : 𝘄 (ρ j) (𝗶 j) ∧ 🔻 (ρ j) (rider 🔹 𝗸 𝗶 j) :=
    F₇.labelled (j₀ := (Subtype.val j)) (r := 𝗷) (r₁ := j) (α := 𝗴) (γ := 𝗵) (parts := 𝗶)
      (p₀ := p₀) hW g₂ g₃ e₁ e₂ rfl rfl rfl hn
  obtain ⟨C',hc,_⟩ := IsPort.select hp
  have hl := guardStock.initial (fun j => (ht j).1) (fun j => (ht j).2) hc s hs
  rw [he] at hl
  have hx : Injective 𝗴 := (F₇.no_overlap g₂.lo (g₂.order.trans g₂.hi)).comp Subtype.val_injective
  have hy : Injective 𝗵 :=
    (F₇.no_overlap (g₃.lo.trans_le g₃.order) g₃.hi).comp Subtype.val_injective
  rw [total_flux hx hy hc (guardStock.gaps hs)]
  exact (sub_eq_iff_eq_add.mpr hl).symm

end AH.Census.Group
