module

public import Pairing.StaticPin
public import Pairing.ReadFleet
public import Pairing.ReadRow
public import Pairing.RideCounted
public import Pairing.RidePathway

/-! # Unregistered passengers keep both timed words -/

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
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {layer : κ → Node X I (side n) → ℝ} {Z₀ : Finset κ}
local notation "𝞗" => (mute δ S D T L v v₁ v₂ E)
local notation "𝞠" => (staticPool δ S D T L v S₀ E)
local notation "𝞡" => (paint I T (overlay 𝞗 layer Z₀))
local notation "𝞢" => (Pulse.Clear I T 𝞗 layer Z₀)
local notation "𝚎" => (F₇.place u₁)
local notation "𝚒" => (subslots d₁ (assignedTimes F₇.times j₀))

include hW
include g₁ in
theorem Fleet.unmarked (he : 𝙺 ∉ E) (hc : 𝞢) (hv : ∀ q ∈ 𝞠, Pulse.moves q → q.valid (finePins I T) → q.valid (finePins I 𝞡)) :
    TimedWord 𝚊 δ 𝞡 (𝚎 j₀) 𝚗 𝚒 := by
  refine TimedWord.copied ((F₇.copied (t := 0) (β := 0) g₁).transport paint_clock)
    g₁.ribbon ?_ ?_
  · intro P' hp
    obtain ⟨hm,_,ho⟩ := (F₇.tally (j₀ := j₀) g₁ hW P').mp hp
    refine hv P' (staticPool.mem.mpr ⟨ho.watched,hm,?_⟩) hm ?_
    · exact fun _ _ hy ho' => he ((ho.unique ho').symm ▸ hy)
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    exact F₇.scan.valid _
  intro u p hu hp
  refine hc.remaining hp ?_
  obtain ⟨q,hq⟩ := (paint_clock _ _).mpr ⟨p,hp⟩
  obtain ⟨b,i,hi,rfl⟩ := g₁.ribbon.member hu
  have ha := g₁.ribbon.where_in (i := b) hi
  have hl := g₁.lo.trans_le (Fin.le_def.mpr ((g₁.band.first b).trans ha.1))
  have hr := (Fin.le_def.mpr (ha.2.le.trans (g₁.band.last b))).trans g₁.hi
  have hold := (fine_some I T).mpr ⟨_,rfl,hq⟩
  have hb := F₇.bin_place (j₀ := j₀) g₁ hi
  obtain rfl := F₇.colour hl hr hold hb
  exact mute.remains hold (F₇.pin_owner hW hl hr hold hb) he

include g₂ g₃ in
theorem Fleet.remaining (he : 𝙺 ∉ E) (hc : 𝞢) (hv : ∀ q ∈ 𝞠, Pulse.moves q → q.valid (finePins I T) → q.valid (finePins I 𝞡)) :
    ReadRoute 𝚊 𝞐 δ 𝞡 𝞑 𝞓 p₀ none 𝞔 := by
  have ho := F₇.original (j₀ := j₀) (p₀ := p₀) g₂ g₃
  exact ⟨F₇.unmarked g₂ hW he hc hv,F₇.unmarked g₃ hW he hc hv,
    ho.1,ho.2.1.2,ho.2.2.2⟩

end AH.Census.Group
