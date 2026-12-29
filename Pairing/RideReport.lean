module

public import Pairing.RideDisturb
public import Pairing.CropTime

/-! # All obstructions touching the inner region come from recorded moving paths -/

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
local notation "𝒟" => Deck e₉ I c₉ () S D T L
local notation "𝒯" => Tagged e₉ c₉ () S T

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖆" => (t₀ a₁)
local notation "𝖇" => (t₀ a₂)
local notation "𝖎" => (during 𝒜 𝖆 𝖇)

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚙" => (𝚊 b₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}
local notation "𝗸" => (𝚐 ∘ f₁)
local notation "𝗽" => (RecordsMoves δ T 𝚊 G₁ V₁ 𝗸)

local notation "𝘃" => (visibleMoves δ S D T L G₁)
def deepSite (δ : I → X) (Y₁ : Finset X) (x : X) :=
  ∀ y, Photo.adjacent δ x y → innerSite δ Y₁ y

local notation "𝘅" => (deepSite δ Y₁)

def Fleet.Retained (d₁ : V → B) (G₁ : Finset (Block X I n)) (f₁ : J → ι) :=
  ∀ a' : MarkSlot F₇.words, slotOf F₇.words a' ∈ Set.range d₁ →
    𝒜 (F₇.mark a') ∈ G₁ → crew F₇.words a' ∈ Set.range f₁

local notation "𝘄" => (F₇.Retained d₁ G₁ f₁)

include g₁

theorem Fleet.report (hs : 𝒯 𝚙 false s) (hd : 𝒯 𝚙 true d)
    (ha : s.site ∈ Y₁) (hb : d.site ∈ Y₁) :
    ∃ a', 𝒜 (F₇.mark a') = .move s d ∧ slotOf F₇.words a' = d₁ b₁ := by
  let k : 𝒟 := ⟨.move s d,d₁ b₁,hs,hd⟩
  have htag : taggedAt e₉ I c₉ () S D T L (d₁ b₁) k := ⟨s,d,rfl,hs,hd⟩
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := htag.interval F₇.ribbon
  have htime : 𝖎 k := by
    rw [during,hl,hr]
    have h₃ := F₇.scan.progress k
    rw [hl,hr] at h₃
    constructor
    · exact h₃.le.trans ((pins_strict X I).monotone
        ((Fin.le_def.mpr (h₂.le.trans (g₁.band.last b₁))).trans g₁.hi))
    exact (pins_strict X I (g₁.lo.trans_le
      (Fin.le_def.mpr ((g₁.band.first b₁).trans h₁)))).trans h₃
  obtain ⟨j,a',ha'⟩ := F₇.show_all k htime rfl hb ha
  have hu := Paths.uses (v := F₇.tiles) j a'
  rw [ha'] at hu
  obtain ⟨l',hl'⟩ := F₇.roster.cover k hu s d rfl
  have he : 𝒜 (F₇.mark l') = .move s d := congrArg (𝒜) hl'
  obtain ⟨s',d',he',hs',_⟩ := (F₇.roster.fires l').tags
  obtain ⟨rfl,rfl⟩ := Placed.move.inj (he'.symm.trans he)
  exact ⟨l',he,hs'.bin F₇.scan.layout hs⟩

theorem Fleet.records (h₀ : 𝘃) (h₁ : 𝘄) (h₂ : ∀ x, V₁ x → 𝘅 x) (hy : Y₁ ⊆ W) :
    𝗽 := by
  rintro b' x' hx ⟨P',hP,ht,s',hs',hx'⟩
  obtain ⟨hw,s₁,d₂,rfl⟩ := h₀ P' hP
  obtain ⟨ha,hb,hu,hv⟩ := hw.import_move F₇.scan.layout ht hs' (h₂ _ hx _ hx') hy
  obtain ⟨k,he,hb'⟩ := F₇.report g₁ (b₁ := b') ha hb hu hv
  obtain ⟨j,hj⟩ := h₁ k ⟨b',hb'.symm⟩ (by rw [he]; exact hP)
  refine ⟨j,?_⟩
  change F₇.words (f₁ j) (d₁ b') ≠ none
  rw [hj,← hb']
  exact k.property

end AH.Census.Group
