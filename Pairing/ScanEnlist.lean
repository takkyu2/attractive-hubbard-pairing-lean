module

public import Pairing.ScanCalibrate

/-! # The two-band admission test for a closed trajectory on the common clock -/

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
local notation "𝙶" => (F₇.words j₀)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚗" => (𝙶 ∘ d₁)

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
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞒" => (F₇.place v j₀)
local notation "𝞓" => (F₇.place v₂ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞖" => (𝙶 ∘ d₂)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝘅" => (deepSite δ Y₁)

local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝚤" => (GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
local notation "𝚥" => (Prepared e₉ δ c₉ () S₁ 𝚊 T K L h t U β η)
local notation "𝚧" => (fun b => duration (Bin.indices (𝚊 b)) (β*scale t U))

open Heat
variable {m : ℕ} {σ D₈ H₈ : ℝ} {allow : X → X → Option Bool → Prop}
local notation "𝚪" => (Prepared e₉ δ c₉ () S₂ 𝞐 T K L h t U β η)
local notation "𝚫" => (fun b => duration (Bin.indices (𝞐 b)) (β*scale t U))
local notation "𝚬" => (fullMenu 𝚊 𝞐 S₁ S₂ (blankRecord T) p₀ 𝚧 𝚫 t β h allow)
local notation "𝚭" => (RouteMenu.issued 𝚬 G m σ D₈ H₈ η)
local notation "𝚮" => (ShownRow 𝚊 𝞐 δ T p₀ 𝚭 𝞑 𝞓 none 𝞔)
local notation "𝚯" => (soloWord I 𝚊 𝚧 m σ D₈ H₈ 𝚗)
local notation "𝚰" => (soloWord I 𝞐 𝚫 m σ D₈ H₈ 𝞖)
local notation "𝚱" => (fun k => site δ (first 𝚊) 𝞑 𝚗 k)
local notation "𝚲" => (fun k => site δ (first 𝞐) 𝞒 𝞖 k)

include g₂ g₃
theorem Fleet.enlisted (hy : Y₁ ⊆ Y) (hz : Y ⊆ W)
    (hl : ∀ k, 𝘅 (𝚱 k)) (hr : ∀ k, 𝘅 (𝚲 k))
    (hp : 𝚥) (hq : 𝚪) (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U)
    (hη : 0 < η) (he : 12*η ≤ 1) (hg : 𝚤)
    (ha : allow 𝞑 𝞓 none) (hu : 𝚯) (hv : 𝚰)
    (he₁ : ∀ b, 𝚗 b ≠ none → b ∉ edgeTimes (first 𝚊))
    (he₂ : ∀ b, 𝞖 b ≠ none → b ∉ edgeTimes (first 𝞐))
    (hm : ∀ b, gapRadius I m σ < mileage G (𝞒 - p₀ b)) : 𝚮 := by
  obtain ⟨h₁,h₂⟩ := F₇.full_calibration (j₀ := j₀) g₂ hp ht hβ hU hη he hg
  obtain ⟨h₃,h₄⟩ := F₇.full_calibration (j₀ := j₀) g₃ hq ht hβ hU hη he hg
  apply F₇.appears g₂ g₃ hy hz hl hr
  · intro b h
    have hb := hm b
    rw [h,sub_self,miles_self] at hb
    exact Nat.not_lt_zero _ hb
  exact ⟨ha,⟨hu,h₁,fun b hb => of_not_not fun hn => he₁ b hn hb⟩,
    ⟨hv,h₃,fun b hb => of_not_not fun hn => he₂ b hn hb⟩,fun _ => hm,mul_ne_zero h₂ h₄⟩

end AH.Census.Group
