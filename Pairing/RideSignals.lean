module

public import Pairing.RidePainted
public import Pairing.GuardData

/-! # Canonical traffic after deletion, for any selection of middle sites -/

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
local notation "𝙺" => (q₀ j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚓" => (site δ 𝚋 (𝚎 j₀) (𝙶 ∘ d₁))
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

local notation "𝘅" => (deepSite δ Y₁)

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝘" => (mute δ S D T L v v₁ v₂ E)
local notation "𝝙" => (staticPool δ S D T L v S₀ E)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)
local notation "𝝢" => (Road δ T 𝚊 𝝘 𝝙 V₂)
local notation "𝝤" => (ContinuousPin T 𝚊 𝝘 V₁)

def Fleet.rest (q₀ : ι → X) (E : Finset X) : {j // q₀ j ∉ E} ↪ ι :=
  Embedding.subtype _

local notation "𝝥" => (Fleet.rest q₀ E)
local notation "𝝦" => (𝚎 ∘ 𝝥)
local notation "𝝧" => (𝚐 ∘ 𝝥)
local notation "𝝨" => (Traffic.reflects 𝝢 δ 𝚋 V₁ 𝝦 𝝧)

include hW g₁

theorem Fleet.signals (hs : S₁ ⊆ S₀) (h₂ : ∀ x, V₁ x → 𝘅 x) (hy : Y₁ ⊆ Y)
    (hc : v₁ ≤ u₁) (hd : u₂ ≤ v₂) (hv : ∀ x, V₁ x → V₂ x) :
    𝝤 ∧ 𝝨 := by
  have hr (j) : j ∈ Set.range 𝝥 ↔ q₀ j ∉ E :=
    ⟨fun ⟨k,hk⟩ => hk ▸ k.property,fun h' => ⟨⟨j,h'⟩,rfl⟩⟩
  have hφ := F₇.masked hW hr (V₁ := V₁) (fun x hx => h₂ x hx _ (.inl rfl)) hy
    g₁.lo g₁.hi hc hd
  exact F₇.roads g₁ staticPool.visible (F₇.background g₁ hW hr hs) h₂
    (fun x hx => (hW x (hy hx)).1) hφ hv

theorem Fleet.allowed (hs : S₁ ⊆ S₀) (h₂ : ∀ x, V₁ x → 𝘅 x) (hy : Y₁ ⊆ Y)
    (hc : v₁ ≤ u₁) (hd : u₂ ≤ v₂) (hv : ∀ x, V₁ x → V₂ x)
    (hj : 𝙺 ∈ E) (hx : ∀ k, V₁ (𝚓 k)) (he : ∀ b, 𝚗 b ≠ none → b ∉ edgeTimes 𝚋) :
    Traffic.allowed 𝝢 δ 𝚋 (𝚎 j₀) 𝚗 := by
  apply F₇.permitted g₁ (F₇.signals g₁ hW hs h₂ hy hc hd hv).2 _ hx he
  rintro ⟨l,hl⟩
  exact l.property ((congrArg q₀ hl).symm ▸ hj)

end AH.Census.Group
