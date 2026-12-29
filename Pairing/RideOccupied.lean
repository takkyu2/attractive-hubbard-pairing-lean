module

public import Pairing.RideLaunch

/-! # At every pin the fleet has distinct positions and exhausts the nearby occupied sites -/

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
local notation "t₀" => pinSlot X I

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
local notation "𝙳" => (F₇.pass j₀)
local notation "𝙶" => (F₇.words j₀)
local notation "𝙺" => (q₀ j₀)
local notation "𝙽" => (replay e₉ δ D F₇.start F₇.words)
local notation "𝙾" => (curve e₉ I D 𝙽 F₇.times (crew F₇.words) F₇.start)
local notation "𝚀" => (F₇.scan.tiled (t := 0) (U := 0) (μ := 0) (β := 0))
local notation "𝚁" => (F₇.roster.follows_all F₇.scan F₇.paths F₇.ticket F₇.origin)
local notation "𝚂" => (atPin (finePins I T) (t₀ u) x)
local notation "𝚃" => (fun j => TraceTo.ends (F₇.pass j))
local notation "𝚅" => (innerSite δ Y₁)
local notation "𝚆" => (𝓦 v 𝙺)
include F₇

def Fleet.place (u : Fin (side n)) (j : ι) :=
  Passage.location D δ (F₇.start j) (F₇.words j) (assignedTimes F₇.times j) u

local notation "𝚄" => (F₇.place u)

theorem Fleet.position : 𝙾 j₀ (t₀ u) = 𝚄 j₀ := F₇.spells.at_row u

theorem Fleet.read : 𝚆 = 𝙶 :=
  F₇.roster.read_word F₇.scan F₇.paths F₇.ticket F₇.spells 𝙳 (F₇.at_seed j₀)

theorem Fleet.no_overlap (hl : a₁ < u) (hr : u ≤ a₂) : Function.Injective 𝚄 := by
  intro j j' he
  apply F₇.paths.simultaneous 𝚀 𝚁 𝚃 (pins_strict X I hl) ((pins_strict X I).monotone hr)
  exact F₇.position.trans (he.trans F₇.position.symm)

theorem Fleet.colour (hl : a₁ < u) (hr : u ≤ a₂) (hp : 𝚂 p) (he : 𝚄 j₀ = x) :
    p = true :=
  F₇.paths.occupied 𝚀 𝚁 𝚃 (pins_strict X I hl) ((pins_strict X I).monotone hr)
    hp (l := j₀) (F₇.position.trans he)

theorem Fleet.covers (hl : a₁ < u) (hr : u ≤ a₂) (hp : 𝚂 true) (hx : 𝚅 x) (hy : x ∈ Y) :
    ∃ j, 𝚄 j = x := by
  have hl' := pins_strict X I hl
  have hr' := (pins_strict X I).monotone hr
  obtain ⟨k,hk,ha⟩ := (𝚀).prev_pin hp (F₇.pins _ _ hl' hr' hy)
  have he : (𝒜 k).leaves.2 = x := congrArg Prod.snd hk
  have hb : (𝒜 k).enters.2 ∈ Y₁ := by
    have hav : availableBlock e₉ c₉ () S D T L (𝒜 k) := k.property
    cases eq : 𝒜 k with
    | quiet s p => rw [eq] at he; change s.site = x at he; change s.site ∈ Y₁; rw [he]; exact hx.1
    | move s d =>
      rw [eq] at he hav
      obtain ⟨i',hs,hd⟩ := hav
      apply hx.2
      rw [← he]
      exact (hs.near_home hd (F₇.scan.read.moves _)).1
  have hh : 𝖎 k := by
    refine ⟨(F₇.scan.progress k).le.trans ?_,?_⟩ <;> rw [hk]
    · exact hr'
    exact hl'
  obtain ⟨j,b₁,hb₁⟩ := F₇.show_all k hh ha hb (by rw [he]; exact hx.1)
  have hc := (𝚁 j b₁).exit
  rw [hb₁,hk] at hc
  exact ⟨j,F₇.position.symm.trans hc⟩

end AH.Census.Group
