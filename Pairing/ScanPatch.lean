module

public import Pairing.ScanPorts
public import Pairing.PatchLocal

/-! # Extract a patch from one closed record sharing the endpoint sets and the erased record -/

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
local notation "𝗚" => (rawList 𝚊 𝞐 δ p₀ test none T)
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}

local notation "𝗻" => (IsPort δ S D T L t U μ β)
local notation "🔺" => (guardStock δ S D T L t U μ β)
local notation "𝗮" => (fun (a : Itinerary X) x => Prod.fst a = x ∨ Prod.fst (Prod.snd a) = x ∨ (∃ k, 𝗟 a k = x ∨ 𝗠 a k = x))
local notation "𝗲" => (F₇.chosenRows v₁ v₂ d₁ d₂ 𝗚)

variable {T₀ : Record X (side n)} {ψ : Strip X I (side n) → ℝ}
local notation "🟩" => (pinSlot X I a₁)
local notation "🟨" => (pinSlot X I a₂)
local notation "🟧" => (LocalScan δ S D T₀ L v (joinedBand S₁ S₂) a₁ a₂ v₁ v₂ t U μ β)
local notation "🟪" => (Cleared δ S D T L)
local notation "🟢" => (fun y => y = a₁ ∨ y = a₂ ∨ y = v₁ ∨ y = v ∨ y = v₂)
local notation "🟡" => (fun y => y = v₁ ∨ y = v ∨ y = v₂)

variable {U₀ : RawKey X n}
local notation "🟤" => (rawExterior 𝚊 𝞐 δ p₀ test none T)
local notation "🔵" => (Finset.image q₀ 𝗲)

def keyFlux (I : Type) [Fintype I] (v₁ v₂ : Fin (side n)) (U₀ : RawKey X n) :=
  remainingFlux (traceBits I U₀.2.2) U₀.1 U₀.2.1 v₁ v₂

include hW g₂ g₃ e₁ e₂
theorem Fleet.patch [Nonempty V] (hi : Injective q₀) (hy : Y₁ ⊆ Y) (hz : Y ⊆ W)
    (hn : T v₂ = none) (hp : ∀ y, 🟡 y → (fun y => ∀ z ∈ Y₁, 𝗻 (pinSlot X I y,z)) y) (he : 🟤 = U₀) (hT : sameClock T T₀)
    (hw : (fun y => ∀ z, Photo.adjacent δ y z → ∀ b, Photo.adjacent δ z b → Y₀ b) x) (hx : ∀ y, Y₀ y → innerSite δ Y₁ y)
    (hc : ∀ y, Y₀ y → ∀ τ, 🟩 < τ → τ ≤ 🟨 → (τ,y) ∈ Pulse.covered 🔺)
    (hl : ∀ y, Y₀ y → ∀ w, 🟢 w → 🟪 w y) (h₀ : ∀ y, Y₀ y → (fun x => ∀ a ∈ 𝗚, 𝗮 a x → (fun a => ∀ k, 𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k)) a) y) :
    ∃ f : 🟧 (keyFlux I v₁ v₂ U₀) x, f.record = T ∧ f.erased = 🔵 ∧ f.area = Y₀ := by
  subst U₀
  refine ⟨⟨T,🔵,Y₀,hw,hT,hc,hl,?_⟩,rfl,rfl,rfl⟩
  intro s hs ha
  have hm := F₇.picked_ports g₃ (hx _ ha).1 hp (rfl : 𝗲 = 𝗲)
  exact F₇.crew_law hW g₂ g₃ e₁ e₂ hi hn hm
    (F₇.chosen_cover g₂ g₃ hy hz (h₀ _ ha))
    (fun _ hj => (F₇.chosen_spec.mp hj).1) (hx _ ha) hy hs

end AH.Census.Group
