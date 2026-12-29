module

public import Pairing.RideLedger
public import Pairing.RideMute
public import Pairing.RidePool

/-! # The muted record represents exactly the complementary set of observed paths -/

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
local notation "𝝘" => (mute δ S D T L v v₁ v₂ E)
local notation "𝝙" => (staticPool δ S D T L v S₀ E)

local notation "𝚲" => (F₇.Painted u₁ u₂ 𝝘 V₁ f₁)
local notation "𝚳" => (F₇.Retained d₁ 𝝙 f₁)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

include hW hR

theorem Fleet.masked (h₂ : ∀ x, V₁ x → innerSite δ Y₁ x) (hy : Y₁ ⊆ Y)
    (ha : a₁ < u₁) (hb : u₂ ≤ a₂) (hc : v₁ ≤ u₁) (hd : u₂ ≤ v₂) :
    𝚲 := by
  intro u' x' p' hl hr hx hp
  rw [mute.at_pin (hc.trans hl) (hr.trans hd) hp]
  have hl' := ha.trans_le hl
  have hr' := hr.trans hb
  constructor
  · rintro ⟨rfl,hn⟩
    have hz := h₂ x' hx
    obtain ⟨j,hj⟩ := F₇.covers hl' hr' hp hz (hy hz.1)
    obtain ⟨k,hk⟩ := (hR j).mpr (fun h => hn ⟨_,h,F₇.pin_owner hW hl' hr' hp hj⟩)
    exact ⟨k,by rw [hk]; exact hj⟩
  rintro ⟨k,hk⟩
  refine ⟨F₇.colour hl' hr' hp hk,?_⟩
  rintro ⟨y',he,ho⟩
  have hh := (F₇.pin_owner hW hl' hr' hp hk).unique ho
  exact (hR (f₁ k)).mp ⟨k,rfl⟩ (hh.symm ▸ he)

include g₁ in
theorem Fleet.background (hs : S₁ ⊆ S₀) : 𝚳 := by
  apply F₇.retained
  intro j hj
  have hz : q₀ j ∈ E := of_not_not fun h' => hj ((hR _).mpr h')
  apply disjoint_left.mpr
  intro P' hp hP
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp
  have ho := F₇.mark_owner hW (F₇.ticketAt d₁ j l)
  apply staticPool.away (S₀ := S₀) ho hz _ hP
  obtain ⟨a',ha,ha'⟩ := (F₇.spells_band (j₀ := j) g₁ l).start
  exact ⟨a',ha,hs ((g₁.ribbon.fill.1.sub l.val) ha')⟩

end AH.Census.Group
