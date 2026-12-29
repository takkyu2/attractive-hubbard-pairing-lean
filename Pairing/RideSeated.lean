module

public import Pairing.RideCrossing
public import Pairing.RidePair
public import Pairing.CropEvent

/-! # All middle seeds in a local display and the tiles they represent -/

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
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓢" => (Survey e₉ δ c₉ S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
local notation "𝓓" => (Sight G Y a₁ a₂ v θ Z k' Z₁)
local notation "𝓕" => (Ready e₉ δ c₉ () S D t U μ β η K L h i G α₁ α₂ a₁ a₂ v k' a Z Z' T)
local notation "𝕔" => (confined e₉ I c₉ () S D L a₁ a₂ v Y x T)

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖆" => (t₀ a₁)
local notation "𝖇" => (t₀ a₂)
local notation "𝖈" => (t₀ v)
local notation "𝖉" => (roaming e₉ I c₉ () S D L a₁ a₂ Y₁ Y T)
local notation "𝖌" => (Wick.Clock.filled (lines δ t U μ β T) 𝒜 𝖆 𝖇 Y)
local notation "𝖍" => (seedAt 𝒜 𝖈)
local notation "𝖎" => (during 𝒜 𝖆 𝖇)
local notation "𝖏" => (enclosed 𝒜 𝖆 𝖇 Y)
local notation "𝖐" => (sameRide 𝒜)

def seated (I : Type) [Fintype I] (W : Finset X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (a₁ a₂ v : Fin (side n)) (Y : Finset X) :=
  Y.filter fun x => confined (Parcel.home W) I (fun _ => ()) () S D L a₁ a₂ v Y x T

local notation "𝖋" => (seated I W S D T L a₁ a₂ v Y)

omit [Fintype B] in
theorem seated_iff : x ∈ 𝖋 ↔ x ∈ Y ∧ 𝕔 := mem_filter

theorem Survey.frame (z : 𝓢) (s : 𝓓) (he : 𝓕) :
    𝒢 ∧ 𝖌 := by
  refine ⟨⟨z.hd,z.band.fill.1,he.prepared.clean.read⟩,?_⟩
  exact fun τ x hl hr hx => (he.buffered.inside _ (s.inner τ x hl hr hx)).2

omit [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀] in
theorem Survey.locate_ride (z : 𝓢) (s : 𝓓) (he : 𝓕)
    (hm : MidClock ω D v) (hn : ¬𝖉) {j : 𝒟}
    (hd : 𝖎 j) (hi : (𝒜 j).live = true)
    (ha : (𝒜 j).enters.2 ∈ Y₁) (hb : (𝒜 j).leaves.2 ∈ Y₁) :
    ∃ x ∈ 𝖋, ∃ k, 𝖍 x k ∧ 𝖐 j k := by
  obtain ⟨g,hf⟩ := z.frame s he
  have hj : 𝖏 j := Classical.byContradiction fun h₀ => hn ⟨j,hd,ha,hb,h₀⟩
  obtain ⟨x,hx,ho,hc,ht⟩ := enclosed.observe g.tiled g.progress hf hi hj hd
    (pins_strict X I s.left).le ((pins_strict X I).monotone s.right)
    (by rw [fine_slot,he.empty]) (hm.still g z.band he.empty)
  exact ⟨x,seated_iff.mpr ⟨hx,ho,hc⟩,ht⟩

end AH.Census.Group
