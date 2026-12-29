module

public import Pairing.RidePulse

/-! # The original motion in a subband is a copy with exactly the stored jump times -/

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
local notation "𝒜" => display e₉ I c₉ () S D T L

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
local notation "𝙹" => (F₇.start j₀)
local notation "𝙽" => (replay e₉ δ D F₇.start F₇.words)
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
local notation "𝚝" => (strand e₉ c₉ () 𝚊 δ (𝚎 j₀) 𝚗)
local notation "𝚞" => (spells e₉ S₁ T 𝚊 δ (𝚎 j₀) 𝚗 h 𝚒)
local notation "𝚟" => (scanDial e₉ S₁ T t β h)
local notation "𝚠" => (copy 𝚟 𝚊 δ T S₁ t β (𝚎 j₀) 𝚗 𝚒)

def Fleet.ticketAt (d₁ : V → B) (j₀ : ι) (l : Steps (F₇.words j₀ ∘ d₁)) :
    MarkSlot F₇.words := ⟨(j₀,d₁ l.val),l.property⟩

def Fleet.jumpAt (d₁ : V → B) (j₀ : ι) (l : Steps (F₇.words j₀ ∘ d₁)) :=
  𝒜 (F₇.mark (F₇.ticketAt d₁ j₀ l))

def Fleet.pieces (d₁ : V → B) (j₀ : ι) := univ.image (F₇.jumpAt d₁ j₀)

local notation "𝚚" => (F₇.pieces d₁ j₀)
local notation "𝚛" => (F₇.jumpAt d₁ j₀)
local notation "𝚜" => (F₇.ticketAt d₁ j₀)

include g₁

theorem Fleet.spells_band : 𝚞 𝚛 := by
  intro l
  have hp := (F₇.roster.fires (𝚜 l)).pulse F₇.scan (S₁ := S₁) (g₁.ribbon.fill.1.sub l.val)
  have he : beforeBin D δ 𝙹 𝙶 (d₁ l.val) = 𝚖 l.val :=
    g₁.band.origin F₇.ribbon g₁.ribbon _
  change Pulse.Jump e₉ S₁ T (D (d₁ l.val))
    (invFun e₉ (𝚖 l.val + direction δ (𝚗 l.val))) (invFun e₉ (𝚖 l.val)) h _ _
  rw [← he]
  exact hp

theorem Fleet.strand_band : 𝚝 := by
  intro l
  let k := 𝚜 l
  have hd := F₇.roster.departure F₇.scan F₇.paths F₇.ticket F₇.origin k
  have he := F₇.spells.departure (w := F₇.times) (x := F₇.start) F₇.ribbon k
  have hp : e₉ (𝙽 k).departure = 𝚖 l.val := hd.symm.trans
    (he.trans (g₁.band.origin F₇.ribbon g₁.ribbon l.val))
  have ha : direction δ (𝚗 l.val) = e₉ (𝙽 k).arrival - e₉ (𝙽 k).departure :=
    F₇.spells.delta k
  refine ⟨⟨_,hp,rfl⟩,⟨(𝙽 k).arrival,?_,rfl⟩⟩
  rw [ha,← hp,add_comm,sub_add_cancel]

theorem Fleet.copied : 𝚠 𝚚 :=
  (F₇.spells_band g₁).copy_of g₁.ribbon.fill.1 (fun _ _ => Iff.rfl)
    (F₇.strand_band g₁)

end AH.Census.Group
