module

public import Pairing.MosaicCharges
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous testing of every menu option and net point -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}

open Collection Wick.Clock GibbsTrace
variable {s₁ s₂ z₀ : Fin (AH.side n')} {b' θ ρ₄ π₄ κ₄ : ℝ} {Z₁ ℓ₄ : ℕ}
    {f : C → X → Record X (AH.side n') → Prop}
    {Q : Record X (AH.side n') → C → Prop}
    {U₀ : C → Finset X}
    {S₁ S₂ : C → Finset (Label m' X)}
    {s : C → ℝ}

variable {N₈ : ℕ} {σ₈ C₈ D₈ : ℝ} {α₈ : Type} [Fintype α₈]
    {ψ₈ : C → α₈ → (Nodes I (netRadius I N₈ C₈) × Nodes I (netRadius I N₈ C₈)) →
      X → Record X (AH.side n') → ℝ}

def menuPassed {A B X C Ω : Type} (Y : C → Finset X) (ψ : C → A → B → X → Ω → ℝ)
    (p : ℝ) (T : Ω) (c : C) :=
  ∀ l j, ∑ x ∈ Y c, ψ c l j x T ≤ p

end Atlas

end AH.Mosaic
