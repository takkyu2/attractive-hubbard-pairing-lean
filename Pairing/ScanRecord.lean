module

public import Pairing.ScanPaths
public import Pairing.RideSignal
public import Pairing.RideReport
public import Pairing.RidePathway

/-! # The actual signals of the electronic record on a scanned region -/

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
local notation "𝙶" => (F₇.words j₀)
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
local notation "𝗹" => (traceBits I T)
local notation "𝗺" => (EndBits δ T 𝚊 𝗹 V₁ 𝚎 𝚐)
local notation "𝗽" => (BinPath δ 𝚋 (Passage.recorded I T 𝚊) (𝚎 j₀) 𝚗)

include g₁
theorem Fleet.full_pins (hx : (∀ x, V₁ x → innerSite δ Y₁ x)) (hy : Y₁ ⊆ Y) :
    F₇.Painted u₁ u₂ 𝗹 V₁ id := by
  intro u x p h₁ h₂ hv hp
  have hl := g₁.lo.trans_le h₁
  have hr := h₂.trans g₁.hi
  rw [← pinned_trace _ _ _ hp]
  constructor
  · intro hn
    have he : p = true := by cases p <;> simp [bit] at hn ⊢
    subst p
    exact F₇.covers hl hr hp (hx x hv) (hy (hx x hv).1)
  rintro ⟨j,hj⟩
  rw [F₇.colour hl hr hp hj]
  simp [bit]

theorem Fleet.full_ends (hx : (∀ x, V₁ x → innerSite δ Y₁ x)) (hy : Y₁ ⊆ Y) (hz : Y ⊆ W) : 𝗺 :=
  F₇.readings g₁ (F₇.full_pins g₁ hx hy) (fun x h => hz (hy (hx x h).1))

theorem Fleet.protected (hx : (∀ x, V₁ x → innerSite δ Y₁ x)) (hy : Y₁ ⊆ Y) (hz : Y ⊆ W) (hv : (∀ k y, Photo.adjacent δ (𝚓 k) y → V₁ y)) : 𝗽 :=
  (F₇.full_ends g₁ hx hy hz).path (fun _ _ he => F₇.free g₁ he) g₁.ribbon hv

end AH.Census.Group
