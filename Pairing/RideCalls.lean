module

public import Pairing.RideOccupied

/-! # Exact positions and itineraries at arbitrary quiet separating faces -/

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

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝓘" => itinerary δ S D T L

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}
local notation "𝓣" => (TraceTo 𝒜 (t₀ a₁) (t₀ a₂) Y)

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓦" => (readWord e₉ δ c₉ () S D T L a₁ a₂)

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝙳" => (F₇.pass j₀)
local notation "𝙵" => (F₇.tiles j₀)
local notation "𝙶" => (F₇.words j₀)
local notation "𝙺" => (q₀ j₀)
local notation "𝚄" => (F₇.place u)
include F₇

theorem Fleet.visit (hm : MidClock ω D u) {k : 𝒟} (ht : 𝓣 k (F₇.length j₀) 𝙵)
    (hx : seedAt 𝒜 (t₀ u) x k) : 𝚄 j₀ = x := by
  have he := F₇.spells.midpoint (w' := F₇.times) (x := F₇.start) ω F₇.ribbon hm j₀
  exact (F₇.position.symm.trans he).trans (F₇.roster.seed_site F₇.scan F₇.paths
    F₇.ticket F₇.spells ht hx ω F₇.ribbon hm F₇.origin)

theorem Fleet.home (hm : MidClock ω D v) : F₇.place v j₀ = 𝙺 :=
  F₇.visit hm 𝙳 (F₇.at_seed j₀)

theorem Fleet.call (hm : MidClock ω D u) (hu : T u = none)
    (hl : a₁ < u) (hr : u ≤ a₂) (hy : ∀ x ∈ Y, innerSite δ W x) :
    𝓘 v u 𝙺 (𝚄 j₀) ∧ 𝓦 u (𝚄 j₀) = 𝙶 ∧ 𝚄 j₀ ∈ Y := by
  obtain ⟨a',y',hs,ht⟩ := meet_mark F₇.scan F₇.ribbon F₇.paths 𝙳 hm hu hl hr
  rw [F₇.visit hm ht hs]
  exact ⟨lift_marks F₇.scan hy 𝙳 (F₇.at_seed j₀) a' hs,
    F₇.roster.read_word F₇.scan F₇.paths F₇.ticket F₇.spells ht hs,
    hs.2.2 ▸ (ht.stays a').1⟩

end AH.Census.Group
