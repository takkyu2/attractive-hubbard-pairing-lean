module

public import Pairing.ScanNear
public import Pairing.PatchNotice
public import Pairing.ScanExposed
public import Pairing.RideSignals

/-! # A local scan detects all retained disturbances -/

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
local notation "𝚊" => (D ∘ d₁)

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

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝘅" => (deepSite δ Y₁)

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}

variable {T₀ : Record X (side n)} {ψ : Strip X I (side n) → ℝ}

variable {U₀ : RawKey X n}

variable {M₁ : RouteMenu (D ∘ d₁) (D ∘ d₂) X X X} [Nonempty X]
    {G₀ : Finset X} {D₁ σ : ℝ} {T' : Record X (side n)}
local notation "𝞰₁" => (RouteMenu.issued M₁ G M σ D₁ H η)
local notation "𝞰₂" => (selectPins 𝚊 𝞐 δ T' 𝞰₁ G₀)
local notation "𝞰₃" => (rawList 𝚊 𝞐 δ p₀ 𝞰₂ none T)
local notation "𝞰₄" => (F₇.chosenRows v₁ v₂ d₁ d₂ 𝞰₃)
local notation "𝞰₅" => (Finset.image q₀ 𝞰₄)
local notation "𝞰₆" => (selectRaw 𝚊 𝞐 δ p₀ T' 𝞰₁ G₀ none T)
local notation "𝞰₇" => (reachSize σ D₁ H)
local notation "𝞰₈" => (MenuTimes M₁ σ D₁)

variable {Zone : X → Prop}
local notation "𝞱₂" => (traceBits I (Prod.snd (Prod.snd U₀)))
local notation "𝞱₄" => (mute δ S D T L v v₁ v₂ E)
local notation "𝞱₅" => (staticPool δ S D T L v S₀ E)
local notation "𝞱₆" => (AtSite δ T 𝚊 𝞱₄ 𝞱₅ x)
local notation "𝞱₉" => (fun y => Photo.adjacent δ x y)
local notation "𝞲₀" => (mute δ S D T L v v₁ v₂ 𝞰₅)

omit [Nonempty X] in
include g₁ hW in
theorem Fleet.at_site (hs : S₁ ⊆ S₀) (hx : 𝘅 x) (hy : Y₁ ⊆ Y)
    (hc : v₁ ≤ u₁) (hd : u₂ ≤ v₂) : 𝞱₆ := by
  have hm (y) (h : y = x) : 𝘅 y := h.symm ▸ hx
  exact ⟨(F₇.signals (E := E) (V₂ := fun _ => True) g₁ hW hs hm hy hc hd
    (fun _ _ => trivial)).1,F₇.exposed_pool g₁ hW hs hm hy hc hd⟩

include hW g₂ g₃ e₁ e₂ in
theorem Fleet.near_equal [Nonempty V] (hy : Y₁ ⊆ Y) (hn : T v₂ = none)
    (he : 𝞰₆ = U₀) (hT' : sameClock T T') (ht : 𝞰₈) (hx : 𝘅 x)
    (h₀ : ∀ y, 𝞱₉ y → (fun y => ∀ z, inBox G (𝞰₇+𝞰₇) (z-y) → 𝘅 z) y) : ∀ y, 𝞱₉ y → (fun y => ∀ u p, T u = some (y,p) → 𝞲₀ (pinSlot X I u,y) = 𝞱₂ (pinSlot X I u,y)) y := by
  subst U₀
  intro y ha u p hp
  have hd (a) (ha' : a ∈ 𝞰₃) (hy' : footprintAt a y) (k : ℕ) :
      𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k) := by
    have hfield (z) (hz : footprintAt a z) : 𝘅 z :=
      h₀ y ha _ (selectPins.diameter hT' ht ha' hy' hz)
    exact ⟨hfield _ (.inr (.inr ⟨k,.inl rfl⟩)),hfield _ (.inr (.inr ⟨k,.inr rfl⟩))⟩
  have hh := F₇.chosen_cover (x := y) g₂ g₃ hy (fun y h => (hW y h).1) hd
  exact (F₇.muted hW g₂ g₃ e₁ e₂ hh
    (fun _ hj => (F₇.chosen_spec.mp hj).1) (hx y ha) hy hn hp).symm

end AH.Census.Group
