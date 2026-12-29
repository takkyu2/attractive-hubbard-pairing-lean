module

public import Pairing.ScanPins

/-! # An interior pair of scanned words passes every recorded-row check -/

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
local notation "𝞐" => (D ∘ d₂)
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞒" => (F₇.place v j₀)
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞖" => (𝙶 ∘ d₂)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝘅" => (deepSite δ Y₁)
variable {test : X → X → Option Bool → Route X I (D ∘ d₁) (D ∘ d₂) → Prop}
local notation "𝗿" => (fun k => site δ (first 𝞐) 𝞒 𝞖 k)
local notation "𝘂" => (ShownRow 𝚊 𝞐 δ T p₀ test 𝞑 𝞓 none 𝞔)

include g₂ g₃
theorem Fleet.appears (hy : Y₁ ⊆ Y) (hz : Y ⊆ W)
    (hl : ∀ k, 𝘅 (site δ (first 𝚊) 𝞑 𝚗 k)) (hr : ∀ k, 𝘅 (𝗿 k))
    (hp : ∀ z, 𝞒 ≠ p₀ z) (ht : test 𝞑 𝞓 none 𝞔) : 𝘂 := by
  let V := innerSite δ Y₁
  have hV : ∀ x, V x → innerSite δ Y₁ x := fun _ h => h
  have hv := F₇.original (p₀ := p₀) (j₀ := j₀) g₂ g₃
  exact ⟨⟨F₇.protected g₂ hV hy hz hl,F₇.protected g₃ hV hy hz hr,
    hv.2.1.2,hv.2.2.2,hv.1,fun _ => hp⟩,ht,
    F₇.row_pins g₂ hV hy (fun k => hl k _ (.inl rfl)),
    F₇.row_pins g₃ hV hy (fun k => hr k _ (.inl rfl))⟩

end AH.Census.Group
