module

public import Pairing.RideSignals

/-! # Retrieve every tile carrying the same global label throughout the time slab -/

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
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖆" => (t₀ a₁)
local notation "𝖇" => (t₀ a₂)

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝙳" => (F₇.pass j₀)
local notation "𝙵" => (F₇.tiles j₀)
local notation "𝙺" => (q₀ j₀)
local notation "𝚁" => (F₇.roster.follows_all F₇.scan F₇.paths F₇.ticket F₇.origin)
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
local notation "𝝖" => (assignedTo δ S D T L v)
local notation "𝝗" => (labelledAt δ S D T L v)
local notation "𝝝" => (pinSlot X I u)
local notation "𝝟" => (𝝗 (𝝝,x))

local notation "𝚸" => (𝝟 𝙺)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

include hW

theorem Fleet.retrieve (hp : 𝝖 P 𝙺)
    (ha : P.enters.1 ≤ 𝖇) (hb : 𝖆 < P.leaves.1) :
    ∃ l, 𝒜 (𝙵 l) = P := by
  let f' (b : Fin (F₇.length j₀+2)) : ℬ := ⟨𝒜 (𝙵 b),W,K,h,F₇.scan,(𝙵 b).property,
    hW _ ((𝙳).stays b).1,hW _ ((𝙳).stays b).2⟩
  obtain ⟨k,hk⟩ := (𝙳).contains
  have hi := F₇.at_seed j₀
  rw [← hk] at hi
  have ht : TraceTo ℬ₁ 𝖆 𝖇 Y (f' k) (F₇.length j₀) f' :=
    ⟨(fun b => (𝙳).row b),(𝙳).starts,(𝙳).ends,⟨k,rfl⟩,
      fun b => (𝙳).live b,fun b => (𝙳).stays b⟩
  obtain ⟨k',l',hs,hg,rfl⟩ := hp
  have he : f' k = k' := seedAt.only 𝒰 hi hs
  rw [← he] at hg
  obtain ⟨l,hl⟩ := (ht.visits 𝒰 tableau_progress).mpr ⟨hg,ha,hb⟩
  exact ⟨l,congrArg (ℬ₁) hl⟩

theorem Fleet.retrieve_pin (hl : a₁ < u) (hr : u ≤ a₂) (hp : 𝚸) : 𝚄 j₀ = x := by
  obtain ⟨P',ha,he⟩ := hp
  obtain ⟨k,j,_,_,rfl⟩ := show 𝝖 P' 𝙺 from ha
  have he' := tableau_progress j
  rw [he] at he'
  obtain ⟨l,hl'⟩ := F₇.retrieve hW ha
    (he'.le.trans ((pins_strict X I).monotone hr)) (by rw [he]; exact pins_strict X I hl)
  have hh := (𝚁 j₀ l).exit
  rw [hl',he] at hh
  exact F₇.position.symm.trans hh

end AH.Census.Group
