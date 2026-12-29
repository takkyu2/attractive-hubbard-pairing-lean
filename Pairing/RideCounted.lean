module

public import Pairing.RideTally

/-! # The jump list extracted from each fleet is the global tally for its label -/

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
local notation "𝙺" => (q₀ j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)
local notation "𝚚" => (F₇.pieces d₁ j₀)
local notation "𝚜" => (F₇.ticketAt d₁ j₀)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))
local notation "𝞕" => (F₇.both d₁ d₂ j₀)

include hW

include g₁ in
theorem Fleet.tally : Tally δ S D T L v S₁ 𝙺 𝚚 := by
  intro P'
  constructor
  · intro hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    have hj := F₇.spells_band (j₀ := j₀) g₁ l
    obtain ⟨u',hu,hu'⟩ := hj.start
    exact ⟨hj.move,⟨_,hu,(g₁.ribbon.fill.1.sub _) hu'⟩,F₇.mark_owner hW (𝚜 l)⟩
  rintro ⟨⟨s',d',rfl⟩,hs,ho⟩
  exact F₇.regain g₁ hW ho hs

include g₂ g₃ in
theorem Fleet.counted : Tally δ S D T L v (S₁ ∪ S₂) 𝙺 𝞕 := by
  intro P'
  rw [Fleet.both,mem_union,F₇.tally g₂ hW,F₇.tally g₃ hW]
  constructor
  · rintro (⟨hm,⟨u',hu,hu'⟩,ho⟩|⟨hm,⟨u',hu,hu'⟩,ho⟩)
    · exact ⟨hm,⟨_,hu,mem_union_left _ hu'⟩,ho⟩
    exact ⟨hm,⟨_,hu,mem_union_right _ hu'⟩,ho⟩
  rintro ⟨hm,⟨u',hu,hu'⟩,ho⟩
  exact (mem_union.mp hu').imp (fun h' => ⟨hm,⟨_,hu,h'⟩,ho⟩)
    fun h' => ⟨hm,⟨_,hu,h'⟩,ho⟩

end AH.Census.Group
