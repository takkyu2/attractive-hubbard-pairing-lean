module

public import Pairing.RidePair
public import Pairing.HeatView

/-! # Exact displacement from the initial to the final observation and back -/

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

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "𝓘" => itinerary δ S D T L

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
local notation "𝓦" => (readWord e₉ δ c₉ () S D T L a₁ a₂)
local notation "𝓥" => (𝓦 v x)
local notation "𝕗" => (Heat.dest δ (𝓥 ∘ ω.first))
local notation "𝕘" => (Heat.dest δ (𝓥 ∘ ω.second))

omit [Fintype X] [Fintype B] [Fintype I] [Fintype P₀] [Fintype Q₀] in
theorem double_dest (r : Word B I) :
    Heat.dest δ (r ∘ ω.afterView.first) =
      Heat.dest δ (r ∘ ω.first) + Heat.dest δ (r ∘ ω.second) := by
  unfold Heat.dest
  rw [Fintype.sum_sum_type]
  rfl

theorem Survey.depart (z : 𝓢) (s : 𝓓) (he : 𝓕) (hy : ∀ b ∈ Y, innerSite δ W b)
    (hx : x ∈ Y) (hc : 𝕔) (hf : T u = none) (hl : a₁ < u) (hr : u ≤ a₂)
    (hv : MidClock ω.afterView D v) (hu : MidClock ω.before D u) :
    ∃ y, 𝓘 u v y x ∧ 𝓦 u y = 𝓥 ∧ y + 𝕗 + 𝕘 = x := by
  obtain ⟨y,b,hi,hw,hv',hu'⟩ := z.pair s he hy hx hc hv hu hf hl hr
  refine ⟨y,hi,hw,?_⟩
  rw [double_dest] at hv'
  have ht : Heat.dest δ (𝓥 ∘ ω.before.first) = 0 := sum_of_isEmpty _
  rw [ht,add_zero] at hu'
  rw [← hu',add_assoc]
  exact hv'

theorem Survey.arrive (z : 𝓢) (s : 𝓓) (he : 𝓕) (hy : ∀ b ∈ Y, innerSite δ W b)
    (hx : x ∈ Y) (hc : 𝕔) (hf : T u = none) (hl : a₁ < u) (hr : u ≤ a₂)
    (hv : MidClock ω.before D v) (hu : MidClock ω.afterView D u) :
    ∃ y, 𝓘 v u x y ∧ 𝓦 u y = 𝓥 ∧ x + 𝕗 + 𝕘 = y := by
  obtain ⟨y,b,hi,hw,hv',hu'⟩ := z.pair s he hy hx hc hv hu hf hl hr
  refine ⟨y,hi.back,hw,?_⟩
  rw [double_dest] at hu'
  have ht : Heat.dest δ (𝓥 ∘ ω.before.first) = 0 := sum_of_isEmpty _
  rw [ht,add_zero] at hv'
  rw [add_assoc]
  exact (congrArg (· + (𝕗 + 𝕘)) hv'.symm).trans hu'

end AH.Census.Group
