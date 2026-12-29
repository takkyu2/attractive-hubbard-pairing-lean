module

public import Pairing.RideInk

/-! # Two serial bands give an actual closed route and its full pair of move sets -/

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
local notation "𝙶" => (F₇.words j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)
local notation "𝚚" => (F₇.pieces d₁ j₀)
local notation "𝚟" => (scanDial e₉ S₁ T t β h)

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
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞒" => (F₇.place v j₀)
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞖" => (𝙶 ∘ d₂)
local notation "𝞘" => (scanDial e₉ S₂ T t β h)
local notation "𝞙" => (Passage.valid δ (fun _ _ _ => True) (fun _ _ _ => True))
local notation "𝞟" => (F₇.pieces d₂ j₀)

def Fleet.pathway (d₁ : V → B) (d₂ : W₀ → B) (j : ι) :
    Route X I (D ∘ d₁) (D ∘ d₂) :=
  ⟨(F₇.place v j,F₇.place v j,F₇.words j ∘ d₁,F₇.words j ∘ d₂),
    subslots d₁ (assignedTimes F₇.times j),subslots d₂ (assignedTimes F₇.times j)⟩

def Fleet.both (d₁ : V → B) (d₂ : W₀ → B) (j : ι) :=
  F₇.pieces d₁ j ∪ F₇.pieces d₂ j

local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞕" => (F₇.both d₁ d₂ j₀)

include g₂ g₃

theorem Fleet.original : 𝞙 𝞑 𝞓 p₀ none (Sigma.fst 𝞔) := by
  refine ⟨rfl,⟨trivial,?_⟩,trivial,?_⟩
  · change Heat.dest δ 𝚗 = 𝞒 - 𝞑
    rw [← F₇.total g₂,add_sub_cancel_left]
  change Heat.dest δ 𝞖 = 𝞓 - 𝞒
  rw [← F₇.total g₃,add_sub_cancel_left]

theorem Fleet.writes : written 𝚟 𝞘 𝚊 𝞐 δ T S₁ S₂ t β 𝞑 𝞔 𝞕 :=
  ⟨𝚚,𝞟,F₇.copied g₂,F₇.copied g₃,rfl⟩

theorem Fleet.joint (hne : i₁ ≠ i₂) :
    Passage.joint δ 𝚋 (fun b => (D (d₂ b)).first)
      (F₇.place v₁ i₁) (F₇.place v₁ i₂)
      (F₇.pathway d₁ d₂ i₁).1 (F₇.pathway d₁ d₂ i₂).1 :=
  ⟨F₇.free g₂ hne,F₇.free g₃ hne⟩

end AH.Census.Group
