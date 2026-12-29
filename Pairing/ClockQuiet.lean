module

public import Pairing.ClockStill
public import Pairing.ClockChange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Active bins of a local panel can be bounded before painting either record -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}
local notation "𝓒₀" => Clear I T₀ F₀ layer Z₀

variable {K' R : ℕ} {E D₀ ν : ℝ}
local notation "𝓿" => (fun i => trail δ b₀ (α i) (words i))
local notation "𝓪" => (fun i => beforeBin A δ (α i) (words i))

def Quiet (j : J ↪ X) (F : J → G) (c : G) (T : Record X (side n)) (A : B → Bin n)
    (F₀ : Node X I (side n) → ℝ) (layer : ι → Node X I (side n) → ℝ)
    (Z : Finset ι) (H : Finset B) :=
  ∀ b, b ∉ H → ∀ k, F k = c →
    SameAt T (A b) F₀ (j k) ∧ ∀ i ∈ Z, SameAt T (A b) (layer i) (j k)

omit [Nonempty J]

theorem quiet (hw : ∀ i ∈ Z₀, Watch T₀ A (layer i) δ (α i) (words i))
    (hg : ∀ b, b ∉ H₀ → ∀ k, F k = c₀ → SameAt T₀ (A b) F₀ (j k))
    (hv : ∀ i ∈ Z₀, ∀ b, words i b ≠ none → ∀ k, F k = c₀ →
      j k = 𝓪 i b ∨ j k = 𝓪 i b + direction δ (words i b) → b ∈ H₀) :
    Quiet j F c₀ T₀ A F₀ layer Z₀ H₀ := by
  intro b hb k hk
  refine ⟨hg b hb k hk,fun i hi => (hw i hi).stays fun hn => ?_⟩
  exact ⟨fun he => hb (hv i hi b hn k hk (.inl he)),fun he => hb (hv i hi b hn k hk (.inr he))⟩

theorem Quiet.stays (hq : Quiet j F c₀ T₀ A F₀ layer Z₀ H₀) (r : R₀)
    (hs : Z₁ ⊆ Z₀) (hc : 𝓒₀) (hb : b ∉ H₀) :
    Group.stays F c₀ (A b) (projected j S (paint I T₀ (overlay F₀ layer Z₁))) := by
  apply same_at_stays (r.fill.1.sub b) (hc.restrict hs).bits
  intro k hk
  have hg := hq b hb k hk
  exact hg.1.sum fun i hi => hg.2 i (hs hi)

theorem watched (hw : ∀ i ∈ Z₀, Watch T₀ A (layer i) δ (α i) (words i)) :
    Starts T₀ A layer 𝓿 Z₀ := by
  intro i hi
  simp only [as_bin]
  exact (hw i hi).initial

end Passage
end AH.Census.Group.Heat.Motion
