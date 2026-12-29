module

public import Pairing.ScanBalance

/-! # Reading the flux after subtraction of both endpoint sets on a local scan -/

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
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}
local notation "𝗣" => (chosen.image q₀)
local notation "𝗧" => (pinSlot X I v₁)
local notation "𝗨" => (pinSlot X I v₂)
local notation "𝗬" => (wipe 𝚊 𝞐 pool T)
local notation "𝗭" => (traceBits I 𝗬)

local notation "𝗴" => (fun j : ↥chosen => F₇.place v₁ (Subtype.val j))
local notation "𝗵" => (fun j : ↥chosen => F₇.place v₂ (Subtype.val j))
local notation "🔹" => (terminals I 𝗴 𝗵 p₀ 𝗧 (pinSlot X I v) 𝗨)
local notation "𝗻" => (IsPort δ S D T L t U μ β)
local notation "𝗼" => (AllPorts 🔹 𝗻)
local notation "🔺" => (guardStock δ S D T L t U μ β)
local notation "𝗿" => (staticPool δ S D T L v (joinedBand S₁ S₂) 𝗣)
local notation "𝘁" => (Set.image Prod.fst pool)
local notation "𝘂" => (Set.image (fun a : Itinerary X => Prod.fst (Prod.snd a)) pool)
local notation "𝘃" => (remainingFlux 𝗭 𝘁 𝘂 v₁ v₂)

theorem Fleet.crew_faces (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) x) (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) :
    (x ∈ 𝘁 ↔ x ∈ Set.range 𝗴) ∧ (x ∈ 𝘂 ↔ x ∈ Set.range 𝗵) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨j,hj,rfl⟩ := h₀ a ha (.inl hx)
    exact ⟨⟨j,hj⟩,hx⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,h₁ j.val j.property,rfl⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨j,hj,rfl⟩ := h₀ a ha (.inr (.inl hx))
    exact ⟨⟨j,hj⟩,hx⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,h₁ j.val j.property,rfl⟩

include hW g₂ g₃ e₁ e₂ in
theorem Fleet.crew_law (hi : Injective q₀) (hn : T v₂ = none) (hp : 𝗼)
    (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) s.site) (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) (hx : innerSite δ Y₁ s.site) (hy : Y₁ ⊆ Y)
    (hs : s ∈ 🔺) : flowAt 𝗿 s = 𝘃 s := by
  have he := F₇.crew_faces h₀ h₁
  rw [F₇.initial_crew hW g₂ g₃ e₁ e₂ hi hn hp hs,remainingFlux,remainingFlux,
    F₇.muted_gradient hW g₂ g₃ e₁ e₂ h₀ h₁ hx hy hn (guardStock.gaps hs),
    cutFlux.congr (s := s) (u₀ := 𝗧) he.1,cutFlux.congr (s := s) (u₀ := 𝗨) he.2]

end AH.Census.Group
