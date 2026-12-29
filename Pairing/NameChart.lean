module

public import Pairing.NameFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unlabelled set of jumps of a joint chart has two readable halves -/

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

local notation "𝐗" => written a a' A A' δ T₀ S S' t β x v V

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {pool base : Finset (Block X I n)} {q₀ : Block X I n}
  {parts' : ι → Finset (Block X I n)} {α' : ι → X} {words' : ι → Word B I}
  {track' : ι → Route X I A A'} {ℓ' : ι → Pick Ξ} {dir : Dir I}

theorem copy.in_bin (hc : 𝓒) (hq : q₀ ∈ V) : ∃ b, begins (A b) q₀ := by
  obtain ⟨_,_,_,_,g,hg,rfl⟩ := hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  exact ⟨_,(hg l).start⟩

theorem written.in_bin (hw : 𝐗) (hq : q₀ ∈ V) :
    (∃ b, begins (A b) q₀) ∨ (∃ b, begins (A' b) q₀) := by
  obtain ⟨_,_,h₁,h₂,rfl⟩ := hw
  exact (mem_union.mp hq).imp h₁.in_bin h₂.in_bin

structure Chart (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (α : ι → X) (γ : Ξ → X)
    (p : Bool → X) (ℓ : ι → Pick Ξ) (track : ι → Route X I A A')
    (parts : ι → Finset (Block X I n)) (Z : Finset ι) : Prop where
  covers : ∀ i ∈ Z, ∀ q ∈ parts i, (∃ b, begins (A b) q) ∨ (∃ b, begins (A' b) q)
  visible : ∀ i ∈ Z, Visible A δ (α i) (track i).1.2.2.1 (parts i) ∧
    Visible A' δ (track i).1.2.1 (track i).1.2.2.2 (parts i)
  common : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j →
    joint δ (fun b => (A b).first) (fun b => (A' b).first) (α i) (α j) (track i).1 (track j).1
  gate : ∀ i ∈ Z, middle p (track i).1.1 (track i).1.2.1 (ℓ i).s
  left : ∀ i ∈ Z, dest δ (track i).1.2.2.1 = (track i).1.1 - α i
  right : ∀ i ∈ Z, dest δ (track i).1.2.2.2 = γ (ℓ i).y - (track i).1.2.1

theorem Chart.front (g : Chart A A' δ α γ p ℓ track parts Z₀) :
    Roster A δ α (fun i => ((track i).1.2.2.1)) parts Z₀ :=
  ⟨fun i hi => (g.visible i hi).1,fun i hi j hj hn => (g.common i hi j hj hn).1.fronts⟩

theorem Chart.rear (g : Chart A A' δ α γ p ℓ track parts Z₀) :
    Roster A' δ (fun i => ((track i).1.2.1)) (fun i => ((track i).1.2.2.2)) parts Z₀ :=
  ⟨fun i hi => (g.visible i hi).2,fun i hi j hj hn => (g.common i hi j hj hn).2.fronts⟩

end Passage
end AH.Census.Group.Heat.Motion
