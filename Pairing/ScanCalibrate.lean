module

public import Pairing.ScanExposed
public import Pairing.MenuScan
public import Pairing.RidePositive
import Mathlib.Tactic.Linarith

/-! # Calibration and positive weight for a fleet path in the canonical full-lattice clock -/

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
local notation "𝚎" => (F₇.place u₁)
local notation "𝚒" => (subslots d₁ (assignedTimes F₇.times j₀))

local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝚤" => (GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
local notation "𝚥" => (Prepared e₉ δ c₉ () S₁ 𝚊 T K L h t U β η)
local notation "𝚦" => (scanDial (Embedding.refl X) S₁ (blankRecord T) t β h)
local notation "𝚧" => (fun b => duration (Bin.indices (𝚊 b)) (β*scale t U))
local notation "𝚨" => (Accurate 𝚦 𝚊 δ 𝚧 η (𝚎 j₀) 𝚗)
local notation "𝚩" => (timing 𝚦 𝚊 δ (𝚎 j₀) 𝚗 𝚒)

include g₁
theorem Fleet.full_calibration (hp : 𝚥) (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U)
    (hη : 0 < η) (he : 12*η ≤ 1) (hg : 𝚤) : 𝚨 ∧ 𝚩 ≠ 0 := by
  have hw := F₇.strand_band (j₀ := j₀) g₁
  have hc := full_dial (u := 𝚧) (η := η) (t := t) (β := β) (h := h)
    (clock_blank (T := T)).swap g₁.ribbon.fill.1 hw
  refine ⟨hc.accurate.mpr (calibrated_word F₇.scan.simple hp ht hβ hU hη he hg hw),?_⟩
  rw [timing_clock (clock_blank (T := T)).swap g₁.ribbon.fill.1]
  exact F₇.time_positive g₁ (includeScan e₉ c₉ ()) ht hβ hg hp.loss hη (by linarith)

end AH.Census.Group
