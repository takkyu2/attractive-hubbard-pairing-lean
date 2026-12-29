module

public import Pairing.NameRead
public import Pairing.SocketBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An actual sweep matrix defined for every subset of active paths -/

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

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

local notation "𝓇" => rider D₁ ℓ 𝔽

omit [Fintype ι] [Fintype Y]
def frame (D : Socket ι Y (Node X I (side n))) (φ : Node X I (side n) → ℝ)
    (l : ι → Pick Y) (f : ι → Route X I A A') (S : Finset ι) :=
  paint I T (overlay φ (rider D l (g.parts l f)) S)

def matrix (D : Socket ι Y (Node X I (side n))) (φ : Node X I (side n) → ℝ)
    (U μ : ℝ) (l : ι → Pick Y) (f : ι → Route X I A A') (S : Finset ι) :=
  lines δ t U μ β (g.frame D φ l f S)

theorem determines : Socket.determined (g.frame D₁ φ) := by
  intro l l' f f' S h
  unfold frame
  congr 1
  funext q
  refine congrArg (φ q + ·) (sum_congr rfl fun i hi => ?_)
  simp only [rider,Pulse.middle,parts,(h i hi).1,(h i hi).2]

theorem known : Socket.determined (g.matrix D₁ φ U μ) :=
  fun l l' f f' S h => congrArg (lines δ t U μ β) (g.determines l l' f f' S h)

theorem changed_in {χ : Node X I (side n) → ℝ} (hi : i ∉ S)
    (he : ∀ u x p, atPin (finePins I T) u x p → 𝓇 i (u,x) ≠ 0 → χ (u,x) = 0) :
    changesIn I (g.frame D₁ φ ℓ f₀ S) (g.frame D₁ φ ℓ f₀ (insert i S)) χ :=
  region hi he

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
