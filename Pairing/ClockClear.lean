module

public import Pairing.ClockTraffic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A feasible family of timed pairs gives a Boolean overlay on the original clock -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "R₀" => Ribbon S A L

local notation "𝓧" => (pinSlot X I u₀,x₀)

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L
local notation "ξ₀" => Wire.zIndex n u₀

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "δ₁" => (fun b => Bin.first (A' b))

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}
local notation "𝐏" => finePins I T₀
local notation "𝐐" => atPin 𝐏 (pinSlot X I u₀) x₀ q
local notation "𝓩" => Covers T₀ F₀ τ A
local notation "𝓩₂" => Covers T₀ F₀ τ' A'

def permits (τ : Traffic B X) (τ' : Traffic C X) (δ : I → X)
    (d : B → ℕ) (d' : C → ℕ) (x : X) (w : Trip X B C I) :=
  τ.allowed δ d x w.2.2.1 ∧ τ'.allowed δ d' w.2.1 w.2.2.2

theorem Follows.zero (h : Follows S S' δ x v φ) (r : R₀) (r' : R₂) (hg : 𝓩) (hg' : 𝓩₂)
    (ha : permits τ τ' δ b₀ δ₁ x v.1) (hp : 𝐐) (hn : φ 𝓧 ≠ 0) : F₀ 𝓧 = 0 := by
  by_cases hu : ξ₀ ∈ S
  · rw [h.first _ _ hu,Wire.pin] at hn
    exact hg.miss (z := v.2.1) r ha.1 hu hp (of_not_not fun he => hn (ite_eq_right he))
  by_cases hv : ξ₀ ∈ S'
  · rw [h.last _ _ hv,Wire.pin] at hn
    exact hg'.miss (z := v.2.2) r' ha.2 hv hp (of_not_not fun he => hn (ite_eq_right he))
  exact (hn (h.outside _ _ hu hv)).elim

theorem Follows.family (r : R₀) (r' : R₂) (hg : 𝓩) (hg' : 𝓩₂)
    (hF : Pulse.physical I T₀ F₀)
    (hf : ∀ i ∈ Z₀, Follows S S' δ (α i) (track i) (layer i))
    (ha : ∀ i ∈ Z₀, permits τ τ' δ b₀ δ₁ (α i) (track i).1)
    (hj : ∀ i ∈ Z₀, ∀ j ∈ Z₀, i ≠ j → joint δ b₀ δ₁ (α i) (α j) (track i).1 (track j).1) :
    Clear I T₀ F₀ layer Z₀ := by
  refine ⟨hF,fun i hi => (hf i hi).physical,?_,?_⟩
  · intro i hi u x p hp hn
    obtain ⟨l,rfl,_⟩ := (fine_some I _).mp hp
    exact (hf i hi).zero r r' hg hg' (ha i hi) hp hn
  intro i hi j hj' hn u x p hp he
  obtain ⟨l,rfl,_⟩ := (fine_some I _).mp hp
  exact (hf i hi).separate (hf j hj') (hj _ hi _ hj' hn) r r' he

end Passage
end AH.Census.Group.Heat.Motion
