module

public import Pairing.ScanShown
public import Pairing.RideSignals

/-! # Localize a disturbance to its exact departure in the retained fleet -/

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
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝘅" => (deepSite δ Y₁)

local notation "𝘃" => (visibleMoves δ S D T L G₁)
local notation "𝘄" => (F₇.Retained d₁ G₁ f₂)

include g₁
theorem Fleet.disturbance (h₀ : 𝘃) (h₁ : 𝘄) (hy : Y₁ ⊆ W) (hx : 𝘅 x)
    (hu : Disturbed δ T (𝚊 b₁) G₁ x) :
    ∃ j : J, ∃ P ∈ G₁, Departure T 𝚊 δ (𝚎 (f₂ j)) (𝚐 (f₂ j)) b₁ P ∧
      ∃ s, P.leg s ∧ Photo.adjacent δ x s.site := by
  obtain ⟨P',hP,ht,s',hs',hx'⟩ := hu
  obtain ⟨hw,s₁,d₂,rfl⟩ := h₀ P' hP
  obtain ⟨ha,hb,hu,hv⟩ := hw.import_move F₇.scan.layout ht hs' (hx _ hx') hy
  obtain ⟨⟨⟨i,b⟩,hk⟩,he,hb'⟩ := F₇.report g₁ (b₁ := b₁) ha hb hu hv
  change b = d₁ b₁ at hb'
  subst b
  have hm := he.symm ▸ hP
  obtain ⟨j,hj⟩ := h₁ ⟨(i,d₁ b₁),hk⟩ ⟨b₁,rfl⟩ hm
  change f₂ j = i at hj
  subst i
  have hmem : .move s₁ d₂ ∈ F₇.pieces d₁ (f₂ j) :=
    mem_image.mpr ⟨⟨b₁,hk⟩,mem_univ _,he⟩
  obtain ⟨b,hdep⟩ := (F₇.copied (t:=0) (β:=0) g₁).spread.covers _ hmem
  have hsame : b = b₁ := hdep.same g₁.ribbon ht
  subst b
  exact ⟨j,_,hP,hdep,s',hs',hx'⟩

end AH.Census.Group
