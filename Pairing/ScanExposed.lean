module

public import Pairing.ScanDisturb

/-! # The erased interior exhibits a visible change next to every residual move -/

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
local notation "𝘅" => (deepSite δ Y₁)

local notation "𝘃" => (visibleMoves δ S D T L G₁)
local notation "𝘄" => (F₇.Retained d₁ G₁ f₂)
local notation "𝘈" => (F₇.Painted u₁ u₂ φ (innerSite δ Y₁) f₂)
local notation "𝘉" => (Passage.Exposed δ T 𝚊 φ G₁ V₂)
local notation "𝝘" => (mute δ S D T L v v₁ v₂ E)
local notation "𝝙" => (staticPool δ S D T L v S₀ E)
local notation "𝝥" => (Fleet.rest q₀ E)
local notation "𝝩" => (Passage.Exposed δ T 𝚊 𝝘 𝝙 V₂)

include g₁
theorem Fleet.exposed (h₀ : 𝘃) (h₁ : 𝘄) (hy : Y₁ ⊆ W)
    (hφ : 𝘈) (hx : ∀ x, V₂ x → 𝘅 x) : 𝘉 := by
  intro b _ x hv hu
  obtain ⟨j,P,_,hp,s,hs,ha⟩ := F₇.disturbance g₁ h₀ h₁ hy (hx _ hv) hu
  obtain ⟨k,hk,he⟩ := hp.place g₁.ribbon hs
  have hh := F₇.readings g₁ hφ (fun _ h => hy h.1)
  refine ⟨s.site,ha,?_⟩
  have hv' := hx _ hv _ ha
  rw [he] at hv' ⊢
  exact hh.visible_move (fun _ _ hn => F₇.free g₁ (f₂.injective.ne hn))
    g₁.ribbon F₇.scan.simple (i := j) hp.step hk hv'

include hW in
theorem Fleet.exposed_pool (hs : S₁ ⊆ S₀) (hx : ∀ x, V₂ x → 𝘅 x)
    (hy : Y₁ ⊆ Y) (hc : v₁ ≤ u₁) (hd : u₂ ≤ v₂) : 𝝩 := by
  have hr (j) : j ∈ Set.range 𝝥 ↔ q₀ j ∉ E :=
    ⟨fun ⟨k,hk⟩ => hk ▸ k.property,fun h' => ⟨⟨j,h'⟩,rfl⟩⟩
  exact F₇.exposed g₁ staticPool.visible (F₇.background g₁ hW hr hs)
    (fun x h => (hW x (hy h)).1)
    (F₇.masked hW hr (fun _ h => h) hy g₁.lo g₁.hi hc hd) hx

end AH.Census.Group
