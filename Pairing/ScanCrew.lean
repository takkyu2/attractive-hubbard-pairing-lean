module

public import Pairing.ScanMeet

/-! # The selected middle labels coincide with the wipe mask on occupied pins -/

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

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}
local notation "𝗗" => (Passage.itinerary δ (first 𝚊) (first 𝞐))
local notation "𝗙" => (fun j => 𝗗 (F₇.place v₁ j) (F₇.place v₂ j) (Sigma.fst (F₇.pathway d₁ d₂ j)))
local notation "𝗛" => (rawAt 𝚊 𝞐)
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}
local notation "𝗣" => (chosen.image q₀)
local notation "𝗦" => (pinSlot X I u)
local notation "𝗩" => (atPin (finePins I T) 𝗦 x)
local notation "𝗪" => (labelledAt δ S D T L v (𝗦,x))

include g₂ g₃
theorem Fleet.erase_owner (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) x)
    (ha : 𝗛 pool u x) (he : F₇.place u j₀ = x) : j₀ ∈ chosen := by
  obtain ⟨it,hi,hl⟩ := ha
  have ht : ∃ k, 𝗟 it k = x ∨ 𝗠 it k = x := by
    rcases hl with ⟨_,_,_,_,k,_,hk⟩|⟨_,_,_,_,k,_,hk⟩
    · exact ⟨k,.inl hk⟩
    exact ⟨k,.inr hk⟩
  obtain ⟨j,hj,rfl⟩ := h₀ it hi (.inr (.inr ht))
  rcases hl with hl|hl
  · exact F₇.along_position (j₀ := j) g₂ hl he ▸ hj
  exact F₇.along_position (j₀ := j) g₃ hl he ▸ hj

include e₁ e₂ in
theorem Fleet.erase_active (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) (hl : v₁ ≤ u) (hr : u < v₂)
    (hj : j₀ ∈ chosen) (he : F₇.place u j₀ = x) : 𝗛 pool u x := by
  refine ⟨_,h₁ _ hj,?_⟩
  rcases lt_or_ge u v with h|h
  · exact .inl (F₇.at_position g₂ ((e₁.exacts u).mpr
      ⟨(pins_strict X I).monotone hl,pins_strict X I h⟩) he)
  exact .inr (F₇.at_position g₃ ((e₂.exacts u).mpr
    ⟨(pins_strict X I).monotone h,pins_strict X I hr⟩) he)

include e₁ e₂ hW in
theorem Fleet.erase_iff (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) x) (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) (hl : v₁ ≤ u) (hr : u < v₂)
    (hx : innerSite δ Y₁ x) (hy : Y₁ ⊆ Y) (hp : 𝗩 true) :
    𝗛 pool u x ↔ ∃ z ∈ 𝗣, 𝗪 z := by
  have hl' := g₂.lo.trans_le hl
  have hr' := hr.le.trans g₃.hi
  constructor
  · intro ha
    obtain ⟨j,hj⟩ := F₇.covers hl' hr' hp hx (hy hx.1)
    exact ⟨_,mem_image.mpr ⟨j,F₇.erase_owner g₂ g₃ h₀ ha hj,rfl⟩,
      F₇.pin_owner hW hl' hr' hp hj⟩
  rintro ⟨_,hz,hz'⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact F₇.erase_active g₂ g₃ e₁ e₂ h₁ hl hr hj (F₇.retrieve_pin hW hl' hr' hz')

end AH.Census.Group
