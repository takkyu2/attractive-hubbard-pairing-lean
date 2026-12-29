module

public import Pairing.ClockSocket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Occupations at a pin in each strip and outside the edited time range -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L
local notation "𝓘" => Within X I S τ₀ τ₁
local notation "𝓙" => Within X I S' τ₁ τ₂

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}
local notation "𝒟" => terminals I α γ p τ₀ τ₁ τ₂
local notation "𝓻" => rider 𝒟 ℓ parts
local notation "𝓦" => written a a' A A' δ T' S S' t β (α o) v (parts o)

variable {φ ψ : Node X I (side n) → ℝ}

structure Follows (S S' : Finset (Coord n)) (δ : I → X) (x : X) (v : Route X I A A')
    (φ : Node X I (side n) → ℝ) : Prop where
  first : ∀ u x₀, Wire.zIndex n u ∈ S →
    φ (pinSlot X I u,x₀) = Wire.pin (location A δ x v.1.2.2.1 v.2.1 u) x₀
  last : ∀ u x₀, Wire.zIndex n u ∈ S' →
    φ (pinSlot X I u,x₀) = Wire.pin (location A' δ v.1.2.1 v.1.2.2.2 v.2.2 u) x₀
  outside : ∀ u x₀, Wire.zIndex n u ∉ S → Wire.zIndex n u ∉ S' → φ (pinSlot X I u,x₀) = 0

theorem written.follows (hw : 𝓦) (hv : valid δ P P' (α o) (γ (ℓ o).y) p (ℓ o).s v.1) (r : R₀) (r' : R₂) (a₀ : 𝓘) (a₁ : 𝓙) :
    Follows S S' δ (α o) v (𝓻 o) := by
  have h := hw.segments hv r r' a₀ a₁
  have hd := a₀.disjoint a₁
  constructor
  · intro u x hu
    simp [h,hu,disjoint_left.mp hd hu]
  · intro u x hu
    simp [h,hu,disjoint_left.mp hd.symm hu]
  intro u x hu hv
  simp [h,hu,hv]

theorem Follows.physical (h : Follows S S' δ x v φ) : Pulse.physical I T φ := by
  intro u x p hp
  obtain ⟨i,rfl,_⟩ := (fine_some I _).mp hp
  by_cases hi : Wire.zIndex n i ∈ S
  · rw [h.first _ _ hi,Wire.pin]; split <;> simp
  by_cases hj : Wire.zIndex n i ∈ S'
  · rw [h.last _ _ hj,Wire.pin]; split <;> simp
  exact Or.inl (h.outside _ _ hi hj)

end Passage
end AH.Census.Group.Heat.Motion
