module

public import Pairing.RideLabel
public import Pairing.RideCalls

/-! # An actual initial point determines its fleet member and its final endpoint -/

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
local notation "ℛ" => finePins I T
local notation "𝒜" => display e₉ I c₉ () S D T L

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝓘" => itinerary δ S D T L

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓦" => (readWord e₉ δ c₉ () S D T L a₁ a₂)

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖆" => (t₀ a₁)
local notation "𝖇" => (t₀ a₂)
local notation "𝖎" => (during 𝒜 𝖆 𝖇)

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝚀" => (F₇.scan.tiled (t := 0) (U := 0) (μ := 0) (β := 0))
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

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

theorem Fleet.board (hm : MidClock ω D u) (hu : T u = none)
    (hl : a₁ < u) (hr : u ≤ a₂) (hx : x ∈ Y₁) (hy : x ∈ Y)
    (ho : onSpan ℛ (t₀ u) x) : ∃ j, 𝚄 j = x := by
  have hl' := pins_strict X I hl
  have hr' := (pins_strict X I).monotone hr
  obtain ⟨k,hk⟩ := ho.seed 𝚀 (by rw [fine_slot,hu]) (F₇.pins _ _ hl' hr' hy)
  have hd : 𝖎 k := ⟨hk.1.1.trans hr',hl'.trans hk.1.2⟩
  have he : (𝒜 k).leaves.2 = x := by
    obtain ⟨s',hs⟩ := hk.2.1
    have hh := hk.2.2
    rw [hs] at hh ⊢
    exact hh
  obtain ⟨j,a,ha⟩ := F₇.show_all k hd hk.live (hk.2.2.symm ▸ hx) (he.symm ▸ hx)
  exact ⟨j,F₇.visit hm {F₇.pass j with contains := ⟨a,ha⟩} hk⟩

omit [Fintype P₀] [Fintype Q₀] in
include g₂ g₃ hW in
theorem Fleet.passenger {B₁ B₂ B₃ B₄ B₅ B₆ B₇ B₈ : Type}
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄]
    [Fintype B₅] [Fintype B₆] [Fintype B₇] [Fintype B₈]
    {ω₁ : Heat.Windows B₁ B₂ B₃ B₄ B} {ω₂ : Heat.Windows B₅ B₆ B₇ B₈ B}
    (hm₁ : MidClock ω₁ D v₁) (hm₂ : MidClock ω₂ D v₂)
    (ht₁ : T v₁ = none) (ht₂ : T v₂ = none) (hx : x ∈ Y₁) (hy : x ∈ Y)
    (ho : 𝓘 v₁ v₂ x y) :
    ∃ j, F₇.place v₁ j = x ∧ F₇.place v₂ j = y ∧ 𝓘 v₁ v x (q₀ j) ∧
      𝓦 v₁ x = F₇.words j := by
  have he := g₂.order.trans g₂.hi
  have hl := g₃.lo.trans_le g₃.order
  obtain ⟨j,hj⟩ := F₇.board hm₁ ht₁ g₂.lo he hx hy ho.started
  have h₁ := F₇.call (j₀ := j) hm₁ ht₁ g₂.lo he hW
  have h₂ := F₇.call (j₀ := j) hm₂ ht₂ hl g₃.hi hW
  rw [hj] at h₁
  exact ⟨j,hj,(h₁.1.back.compose h₂.1).unique ho,h₁.1.back,h₁.2.1⟩

end AH.Census.Group
