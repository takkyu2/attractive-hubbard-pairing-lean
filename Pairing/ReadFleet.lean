module

public import Pairing.ReadUnique
public import Pairing.RideBits

/-! # The observed word of an occupant in a scanned band -/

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
local notation "𝙸" => (assignedTimes F₇.times j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚎" => (F₇.place u₁)
local notation "𝚒" => (subslots d₁ 𝙸)
local notation "𝚖" => (beforeBin 𝚊 δ (𝚎 j₀) (𝙶 ∘ d₁))
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

include g₁

theorem Fleet.timed : TimedWord 𝚊 δ T (𝚎 j₀) 𝚗 𝚒 := by
  refine TimedWord.copied (F₇.copied (t := 0) (β := 0) g₁) g₁.ribbon ?_ ?_
  · intro P' hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    exact F₇.scan.valid _
  intro u p hu hp
  obtain ⟨b,i,hi,rfl⟩ := g₁.ribbon.member hu
  have ha := g₁.ribbon.where_in (i := b) hi
  refine F₇.colour (j₀ := j₀)
    (g₁.lo.trans_le (Fin.le_def.mpr ((g₁.band.first b).trans ha.1)))
    ((Fin.le_def.mpr (ha.2.le.trans (g₁.band.last b))).trans g₁.hi)
    ((fine_some I _).mpr ⟨_,rfl,hp⟩) ?_
  exact F₇.bin_place g₁ hi

theorem Fleet.decodes (hW : ∀ x ∈ Y, innerSite δ W x) (b : V) (hb : 𝚗 b ≠ none) :
    Decodes δ T (𝚊 b) (𝚖 b) := by
  refine Decodes.of_regular (F₇.scan.layout.sub (d₁ b)) (hW _ ?_) (F₇.scan.read.moves _)
  let l : Steps 𝚗 := ⟨b,hb⟩
  have he : (F₇.jumpAt d₁ j₀ l).lower.site = 𝚖 b :=
    (F₇.spells_band g₁).pre (F₇.strand_band g₁) l
  rw [← he]
  obtain ⟨m,hm⟩ := F₇.ticket (F₇.ticketAt d₁ j₀ l)
  unfold Fleet.jumpAt
  rw [hm]
  exact ((F₇.pass _).stays m).1

theorem Fleet.decode_word (hW : ∀ x ∈ Y, innerSite δ W x)
    {a : Word V I} {z₁ : Slots 𝚊 a}
    (hw : TimedWord 𝚊 δ T (𝚎 j₀) a z₁) : 𝚗 = a ∧ HEq 𝚒 z₁ :=
  (F₇.timed g₁).unique hw F₇.scan.simple (F₇.decodes g₁ hW)

end AH.Census.Group
