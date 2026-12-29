module

public import Pairing.GuardCombine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Data shared by all insertions on the two fixed time intervals -/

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

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}

variable {G₀ : Finset (Strip X I (side n))}

structure Strips (T : Record X (side n)) (A : B → Bin n) (A' : C → Bin n)
    (S S' : Finset (Coord n)) (L : ℕ) (u v w : Stamp (side n) (Sweep.width X I))
    (α : ι → X) (γ : Ξ → X) (p : Bool → X) (P : Socket ι Ξ (Strip X I (side n))) : Prop where
  front : Ribbon S A L
  rear : Ribbon S' A' L
  early : Within X I S u v
  late : Within X I S' v w
  bins : twoBins A
  bins' : twoBins A'
  reads : seenEnds T A A' α γ p
  shows : Sockets I T P (terminals I α γ p u v w)
  x : Injective α
  y : Injective γ

structure Surroundings (δ : I → X) (T : Record X (side n)) (A : B → Bin n) (A' : C → Bin n)
    (τ : Traffic B X) (τ' : Traffic C X) (F : Node X I (side n) → ℝ)
    (base : Finset (Block X I n)) : Prop where
  bits : Pulse.physical I T F
  first : Covers T F τ A
  last : Covers T F τ' A'
  clear : Screen δ T τ A base
  clear' : Screen δ T τ' A' base
  end₁ : BoundaryTimes τ A
  end₂ : BoundaryTimes τ' A'

structure Insertions (δ : I → X) (T : Record X (side n)) (A : B → Bin n) (A' : C → Bin n)
    (S S' : Finset (Coord n)) (τ : Traffic B X) (τ' : Traffic C X)
    (α : ι → X) (γ : Ξ → X) (p : Bool → X) (ℓ : ι → Pick Ξ)
    (track : ι → Route X I A A') (parts : ι → Finset (Block X I n))
    (u v w : Stamp (side n) (Sweep.width X I)) (Z : Finset ι) : Prop where
  paths : Chart A A' δ α γ p ℓ track parts Z
  steps : ∀ i ∈ Z, Segments T δ (α i) (track i) (parts i)
  bits : ∀ i ∈ Z, Follows S S' δ (α i) (track i) (rider (terminals I α γ p u v w) ℓ parts i)
  passes : ∀ i ∈ Z, permits τ τ' δ (fun b => (A b).first) (fun b => (A' b).first) (α i) (track i).1

def AllPorts {V : Type} (P : Socket ι Ξ V) (f : V → Prop) :=
  (∀ i, f (P.early i)) ∧ (∀ y, f (P.late y)) ∧ (∀ b, f (P.gain b)) ∧ (∀ b, f (P.loss b))

theorem AllPorts.at_link {V : Type} {P : Socket ι Ξ V} {f : V → Prop}
    (hf : AllPorts P f) (i : ι) : f (P.up ℓ Z₀ i) ∧ f (P.down ℓ Z₀ i) := by
  rw [Socket.up,Socket.down]
  by_cases h : i ∈ Z₀
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨hf.2.2.1 _,hf.2.2.2 _⟩
  rw [ite_eq_right h,ite_eq_right h]
  exact ⟨hf.2.1 _,hf.1 _⟩

theorem Strips.spaces (h : Strips T₀ A A' S S' L τ₀ τ₁ τ₂ α γ p ports) :
    Spaced T₀ ports :=
  spaced h.shows h.front h.rear h.early h.late h.bins h.bins' h.reads h.x h.y

theorem Strips.disjoint (h : Strips T₀ A A' S S' L τ₀ τ₁ τ₂ α γ p ports) :
    Disjoint S S' := h.early.disjoint h.late

end Passage
end AH.Census.Group.Heat.Motion
