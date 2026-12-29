module

public import Pairing.ClockSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The field at an observed site always reads one of the two endpoint occupations -/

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

local notation "𝓒" => copy a A δ T' S t β x w z V
variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "w₀" => location A δ x w z
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

local notation "𝐗" => written a a' A A' δ T₀ S S' t β x v V
local notation "𝐘" => Follows S S' δ x v φ

structure Watch (T : Record X (side n)) (A : B → Bin n) (φ : Node X I (side n) → ℝ)
    (δ : I → X) (x : X) (w : Word B I) : Prop where
  initial : Samples T A φ (fun b => Wire.pin (beforeBin A δ x w b))
  final : ∀ b i y, i < (A b).len → Tail T (A b) y i →
    φ (pinSlot X I ((A b).stage i),y) =
      Wire.pin (beforeBin A δ x w b + direction δ (w b)) y
  either : ∀ b i y, i < (A b).len →
    φ (pinSlot X I ((A b).stage i),y) = Wire.pin (beforeBin A δ x w b) y ∨
    φ (pinSlot X I ((A b).stage i),y) =
      Wire.pin (beforeBin A δ x w b + direction δ (w b)) y

theorem copy.watch (hc : 𝓒) (r : R₀) (hp : ∀ u y, Wire.zIndex n u ∈ S →
    φ (pinSlot X I u,y) = Wire.pin (w₀ u) y) :
    Watch T' A φ δ x w := by
  constructor
  · intro b i y q hi _ hl
    rw [hp _ _ (r.sub hi)]
    exact (hc.boundary r hi).1 hl
  · intro b i y hi hl
    rw [hp _ _ (r.sub hi)]
    exact (hc.boundary r hi).2 hl
  intro b i y hi
  have ha := r.where_in (i := b) hi
  rw [hp _ _ (r.sub hi),spot r z ha.1 ha.2]
  split <;> simp

theorem written.watch (hw : 𝐗) (hf : 𝐘) (r : R₀) (r' : R₂) :
    Watch T₀ A φ δ x v.1.2.2.1 ∧ Watch T₀ A' φ δ v.1.2.1 v.1.2.2.2 := by
  obtain ⟨_,_,h₁,h₂,_⟩ := hw
  exact ⟨h₁.watch r hf.first,h₂.watch r' hf.last⟩

end Passage
end AH.Census.Group.Heat.Motion
