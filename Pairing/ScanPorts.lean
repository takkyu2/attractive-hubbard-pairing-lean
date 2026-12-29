module

public import Pairing.ScanPick
public import Pairing.ScanLaw

/-! # Interior endpoints supply actual strip sockets for the finite cohort -/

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

variable {chosen : Finset ι}
local notation "𝗧" => (pinSlot X I v₁)
local notation "𝗨" => (pinSlot X I v₂)

local notation "𝗴" => (fun j : ↥chosen => F₇.place v₁ (Subtype.val j))
local notation "𝗵" => (fun j : ↥chosen => F₇.place v₂ (Subtype.val j))
local notation "𝗻" => (IsPort δ S D T L t U μ β)
local notation "𝗰" => (F₇.chosenRows v₁ v₂ d₁ d₂ pool)

variable {T₀ : Record X (side n)} {ψ : Strip X I (side n) → ℝ}
local notation "🟡" => (fun y => y = v₁ ∨ y = v ∨ y = v₂)

include g₃
theorem Fleet.picked_ends (h₀ : j₀ ∈ 𝗰) :
    F₇.place v₁ j₀ ∈ Y₁ ∧ F₇.place v₂ j₀ ∈ Y₁ := by
  have hh := (F₇.chosen_spec.mp h₀).2
  have hx : 𝘅 (site δ (first 𝚊) (F₇.place v₁ j₀) (F₇.words j₀ ∘ d₁) 0) := (hh 0).1
  simp only [site,before,not_lt_zero,filter_false,walked,sum_empty,add_zero] at hx
  have hd : Heat.dest δ (F₇.words j₀ ∘ d₂) = F₇.place v₂ j₀ - F₇.place v j₀ := by
    rw [← F₇.total g₃,add_sub_cancel_left]
  have hy : 𝘅 (F₇.place v₂ j₀) := by
    rw [← final_position (first 𝞐) hd]
    exact (hh _).2
  exact ⟨(hx _ (.inl rfl)).1,(hy _ (.inl rfl)).1⟩

theorem Fleet.picked_ports (hx : x ∈ Y₁) (hp : ∀ y, 🟡 y → (fun y => ∀ z ∈ Y₁, 𝗻 (pinSlot X I y,z)) y) (hc : chosen = 𝗰) :
    AllPorts (terminals I 𝗴 𝗵 (fun _ => x) 𝗧 (pinSlot X I v) 𝗨) 𝗻 := by
  subst chosen
  exact ⟨fun i => hp _ (.inl rfl) _ (F₇.picked_ends g₃ i.property).1,
    fun j => hp _ (.inr (.inr rfl)) _ (F₇.picked_ends g₃ j.property).2,
    fun _ => hp _ (.inr (.inl rfl)) _ hx,fun _ => hp _ (.inr (.inl rfl)) _ hx⟩

end AH.Census.Group
