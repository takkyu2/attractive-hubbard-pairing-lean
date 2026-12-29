module

public import Pairing.ScanFollow

/-! # Identify the two coarse trajectories and both endpoints of any interior closed row -/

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
local notation "𝗔" => (Passage.recorded I T 𝚊)
local notation "𝗕" => (Passage.recorded I T 𝞐)
local notation "𝗖" => (BinTrip δ (first 𝚊) (first 𝞐) 𝗔 𝗕 p₀ x y none trip)
local notation "𝗗" => (Passage.itinerary δ (first 𝚊) (first 𝞐))
local notation "𝗘" => (𝗗 x y trip)
local notation "𝗙" => (fun j => 𝗗 (F₇.place v₁ j) (F₇.place v₂ j) (Sigma.fst (F₇.pathway d₁ d₂ j)))
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

include g₂ g₃ in
theorem Fleet.identify [Nonempty V] (hy : Y₁ ⊆ Y) (hz : Y ⊆ W)
    (ht : 𝗖) (hh : (fun a => ∀ k, 𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k)) 𝗘) : ∃ j, 𝗙 j = 𝗘 := by
  have h₁ := F₇.full_ends g₂ (V₁ := innerSite δ Y₁) (fun _ => id) hy hz
  have h₂ := F₇.full_ends g₃ (V₁ := innerSite δ Y₁) (fun _ => id) hy hz
  have hx : innerSite δ Y₁ x := by
    have hh' : 𝘅 (site δ (first 𝚊) x trip.2.2.1 0) := (hh 0).1
    simp only [site,before,not_lt_zero,filter_false,walked,sum_empty,add_zero] at hh'
    exact hh' _ (.inl rfl)
  obtain ⟨j,hj⟩ := EndBits.owner h₁ ht.early hx
  have hl := h₁.follow (fun _ _ he => F₇.free g₂ he) g₂.ribbon ht.early (fun k => (hh k).1) hj
  have he := F₇.original (j₀ := j) (p₀ := p₀) g₂ g₃
  have hm : F₇.place v j = trip.2.1 := by
    have hm' : trip.1 = trip.2.1 := ht.mid
    rw [← hm',← final_position (first 𝚊) ht.left]
    exact (final_position (first 𝚊) he.2.1.2).symm.trans (hl _)
  have hr := h₂.follow (fun _ _ he => F₇.free g₃ he) g₃.ribbon ht.late (fun k => (hh k).2) hm
  have hu : F₇.place v₂ j = y := by
    rw [← final_position (first 𝞐) ht.right]
    exact (final_position (first 𝞐) he.2.2.2).symm.trans (hr _)
  exact ⟨j,Prod.ext hj (Prod.ext hu (Prod.ext (funext hl) (funext hr)))⟩

end AH.Census.Group
