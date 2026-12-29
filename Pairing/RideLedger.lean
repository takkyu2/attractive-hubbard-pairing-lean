module

public import Pairing.RideOwner

/-! # The global owner of a pin or jump equals its observed seed -/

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
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝒜" => display e₉ I c₉ () S D T L

variable [Fintype B] {P : Block X I n}
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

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
local notation "𝙳" => (F₇.pass j₀)
local notation "𝙵" => (F₇.tiles j₀)
local notation "𝙺" => (q₀ j₀)
local notation "𝚁" => (F₇.roster.follows_all F₇.scan F₇.paths F₇.ticket F₇.origin)
local notation "𝚂" => (atPin (finePins I T) (t₀ u) x)
local notation "𝚄" => (F₇.place u)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝖" => (assignedTo δ S D T L v)
local notation "𝝗" => (labelledAt δ S D T L v)
local notation "𝝝" => (pinSlot X I u)
local notation "𝝟" => (𝝗 (𝝝,x))

local notation "𝚸" => (𝝟 𝙺)

variable (hW : ∀ x ∈ Y, innerSite δ W x)
include hW

theorem Fleet.owner (l : Fin (F₇.length j₀ + 2)) :
    𝝖 (𝒜 (𝙵 l)) 𝙺 := by
  let f' (b : Fin (F₇.length j₀+2)) : ℬ := ⟨𝒜 (𝙵 b),W,K,h,F₇.scan,(𝙵 b).property,
    hW _ ((𝙳).stays b).1,hW _ ((𝙳).stays b).2⟩
  have hr : RideRow ℬ₁ f' := fun b => (𝙳).row b
  obtain ⟨k,hk⟩ := (𝙳).contains
  have hi := F₇.at_seed j₀
  rw [← hk] at hi
  exact ⟨f' k,f' l,hi,sameRide.trans 𝒰 (.inr (hr.prefix k)) (.inl (hr.prefix l)),rfl⟩

theorem Fleet.mark_owner (k : MarkSlot F₇.words) :
    𝝖 (𝒜 (F₇.mark k)) (q₀ (crew F₇.words k)) := by
  obtain ⟨l,hl⟩ := F₇.ticket k
  rw [hl]
  exact F₇.owner hW _

theorem Fleet.pin_owner (hl : a₁ < u) (hr : u ≤ a₂) (hp : 𝚂 p) (he : 𝚄 j₀ = x) :
    𝚸 := by
  obtain ⟨l,h₁,h₂⟩ := F₇.paths.intervals j₀ (t₀ u) (pins_strict X I hl)
    (((pins_strict X I).monotone hr).trans (𝙳).ends.2.le)
  exact ⟨_,F₇.owner hW l,(𝚁 j₀ l).pin (z := (t₀ u,x)) (F₇.scan.valid _) h₁ h₂ hp (F₇.position.trans he)⟩

end AH.Census.Group
