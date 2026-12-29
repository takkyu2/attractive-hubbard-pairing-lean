module

public import Pairing.StreamCommon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A path occupation reconstructed from its initial point, ordinary moves, cut and terminal point -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

def middle (D : Socket ι Ω (Node X I (side n))) (ℓ : ι → Pick Ω) (i : ι)
    (w : Node X I (side n)) :=
  if (ℓ i).s ≠ none then
    signal (D.gain ((ℓ i).s.getD false)) w - signal (D.loss ((ℓ i).s.getD false)) w
  else 0

def rider (D : Socket ι Ω (Node X I (side n))) (ℓ : ι → Pick Ω)
    (parts : ι → Finset (Block X I n)) (i : ι) (w : Node X I (side n)) :=
  signal (D.early i) w + (∑ z ∈ parts i, thrust z w) +
    middle D ℓ i w - signal (D.late (ℓ i).y) w

def shows (I : Type) [Fintype I] (T : Record X (side n)) (s : Strip X I (side n))
    (u : Node X I (side n)) := uncolored I T s ∧ holdsAt s u

structure Sockets (I : Type) [Fintype I] (T : Record X (side n))
    (C : Socket ι Ω (Strip X I (side n))) (D : Socket ι Ω (Node X I (side n))) : Prop where
  early : ∀ i, shows I T (C.early i) (D.early i)
  late : ∀ y, shows I T (C.late y) (D.late y)
  gain : ∀ b, shows I T (C.gain b) (D.gain b)
  loss : ∀ b, shows I T (C.loss b) (D.loss b)

namespace Sockets
variable (g : Sockets I T₀ C₀ D₀)
include g

theorem split (hs : uncolored I T₀ s) :
    gradient (middle D₀ ℓ o) s = central C₀ ℓ s o := by
  by_cases hv : (ℓ o).s ≠ none
  · have ha := g.gain ((ℓ o).s.getD false)
    have hd := g.loss ((ℓ o).s.getD false)
    rw [central,ite_eq_left hv,← holdsAt.derivative hs ha.1 ha.2,← holdsAt.derivative hs hd.1 hd.2]
    simp only [gradient,middle,ite_eq_left hv]
    ring
  simp [gradient,middle,central,hv]

theorem effect (hs : uncolored I T₀ s) (hv : ∀ z ∈ parts o, Common I T₀ z) :
    gradient (rider D₀ ℓ parts o) s = pathNet C₀ ℓ s o (parts o) := by
  have he : (∑ z ∈ parts o, incidence s z) = ∑ z ∈ parts o, gradient (thrust z) s :=
    sum_congr rfl fun z hz => ((hv _ hz).effect hs).symm
  have ha := g.early o
  have hd := g.late (ℓ o).y
  rw [pathNet,he,pending,← g.split hs,← holdsAt.derivative hs ha.1 ha.2,
    ← holdsAt.derivative hs hd.1 hd.2]
  simp only [gradient,rider,sum_sub_distrib]
  ring

end Sockets

end Pulse
end AH.Census.Group
