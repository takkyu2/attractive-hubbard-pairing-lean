module

public import Pairing.CorridorFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Observations around the two end cells sufficient for every allowed destination -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L}

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)

variable {t : Trip X B C I} {A₁ : X → X → Word B I → Prop} {A₂ : X → X → Word C I → Prop}

variable {α α' : Type} [Fintype α] [Fintype α']
    {z₀ : α → X} {w₀ : α → Word B I} {z₁ : α' → X} {w₁ : α' → Word C I}
    {U : Finset X}

variable {r₀ : ℝ}
variable {b b' : X}

def Stock (m N : ℕ) (σ D H η Z r c : ℝ) (i : ι) (l : Pick Y) : Prop :=
  ∃ (α α' : Type) (_ : Fintype α) (_ : Fintype α')
      (z₀ : α → X) (w₀ : α → Word B I) (z₁ : α' → X) (w₁ : α' → Word C I)
      (b b' : X),
    Corridor g A R.u R.early (R.a i l) m σ D H η (R.x i) z₀ w₀ ∧
    Corridor g A' R.u' R.late (R.a' i l) m σ D H η (R.y l.y) z₁ w₁ ∧
    Samples g z₀ w₀ (first A) R.u m N σ Z b b ∧
    Samples g z₁ w₁ (first A') R.u' m N σ Z b' b' ∧
    inBox g r (b-R.x i) ∧ inBox g r (b'-R.y l.y) ∧
    away g z₀ (gapRadius I m σ) (R.x i) ∧
    away g (arrival z₁ w₁ δ) (gapRadius I m σ) (R.y l.y) ∧
    (l.s = none → ∃ U : Finset X, (U.card:ℝ) ≤ c*loadScale I m σ ∧
      (∀ j, arrival z₀ w₀ δ j ∈ U) ∧ (∀ j, z₁ j ∈ U) ∧ ∀ a, R.mid a ∈ U) ∧
    (∀ a, l.s = some a →
      away g (arrival z₀ w₀ δ) (gapRadius I m σ) (R.mid a) ∧
      away g z₁ (gapRadius I m σ) (R.mid (!a)))

def FitsPick (σ D : ℝ) (i : ι) (l : Pick Y) :=
  match l.s with
  | none => inBox g (D*σ - ⌊σ⌋₊) (R.y l.y - R.x i)
  | some a => inBox g (D*σ) (R.mid a - R.x i) ∧ inBox g (D*σ) (R.y l.y - R.mid (!a))

end Rules
end Passage
end AH.Census.Group.Heat.Motion
