module

public import Pairing.ClockInterval
public import Pairing.StreamRider
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two time strips and the oriented central socket -/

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
local notation "ζ₀" => Pulse.signal

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}
theorem Within.disjoint (a : 𝓘) (b : 𝓙) : Disjoint S S' := by
  apply disjoint_left.mpr
  intro u ha hb
  obtain ⟨i,rfl⟩ := (Wire.zIndex n).surjective u
  exact not_lt_of_ge ((b.exacts i).mp hb).1 ((a.exacts i).mp ha).2

def terminals (I : Type) [Fintype I] (α : ι → X) (γ : Ξ → X) (p : Bool → X)
    (l m h : Stamp (side n) (Sweep.width X I)) : Socket ι Ξ (Node X I (side n)) where
  early i := (l,α i)
  late j := (h,γ j)
  gain b := (m,p (!b))
  loss b := (m,p b)

local notation "𝒟" => terminals I α γ p τ₀ τ₁ τ₂
local notation "𝓻" => rider 𝒟 ℓ parts
local notation "𝓦" => written a a' A A' δ T' S S' t β (α o) v (parts o)

omit [AddCommGroup X] in
theorem central_step (hm : middle p e f (ℓ o).s) (q : Node X I (side n)) :
    Pulse.middle 𝒟 ℓ o q = ζ₀ (τ₁,f) q - ζ₀ (τ₁,e) q := by
  cases h : (ℓ o).s with
  | none =>
    rw [h] at hm
    have : e = f := hm
    simp [Pulse.middle,h,this]
  | some z =>
    rw [h] at hm
    obtain ⟨rfl,rfl⟩ := (show e = p z ∧ f = p (!z) from hm)
    simp [Pulse.middle,h,terminals]

theorem written.segments (hw : 𝓦) (hv : valid δ P P' (α o) (γ (ℓ o).y) p (ℓ o).s v.1) (r : R₀) (r' : R₂)
    (a₀ : 𝓘) (a₁ : 𝓙) (u₀ : Fin (side n)) (x₀ : X) :
    𝓻 o (pinSlot X I u₀,x₀) =
    (if Wire.zIndex n u₀ ∈ S then Wire.pin (location A δ (α o) v.1.2.2.1 v.2.1 u₀) x₀ else 0) +
    (if Wire.zIndex n u₀ ∈ S' then Wire.pin (location A' δ v.1.2.1 v.1.2.2.2 v.2.2 u₀) x₀ else 0) := by
  obtain ⟨U₁,U₂,h₁,h₂,he⟩ := hw
  have hd := h₁.inside.disjoint h₂.inside (a₀.disjoint a₁)
  rw [rider,he,sum_union hd,central_step hv.1,← a₀.segment r h₁ hv.2.1.2,
    ← a₁.segment r' h₂ hv.2.2.2]
  simp only [terminals]
  ring

end Passage
end AH.Census.Group.Heat.Motion
