module

public import Pairing.PatrolCost
public import Pairing.HitchTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unconditioned motion rate for both orientations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "x₀" => (m:ℝ)

variable {D π s : ℝ}

open Stopping

def stableTrip {B : Type} [Fintype B] (m : ℕ) (σ : ℝ) (d : B → ℕ) (u : B → ℝ) (z : Word B I) :=
  preparedBoth (regime I m σ) d u ((runway I m σ)^2) ((m:ℝ)^2*runway I m σ) z

def rushRate (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  (24*σ^2+4*(Fintype.card I:ℝ))*Real.exp (-(60*(m:ℝ)))

def rushFee (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  Real.sqrt (rushRate I m σ + rushRate I m σ) * Real.exp (8*(Fintype.card I:ℝ))

theorem missed_motion {B : Type} [Fintype B] {u : B → ℝ} {d : B → ℕ}
    (h : Broad I m σ D) (hm : 62 ≤ x₀) (hu : ∀ b, 0 ≤ u b) (hc : ∀ b, u b ≤ 1)
    (ht : (∑ b, u b) ≤ 4*σ^2) (hd : Function.Injective d) :
    restricted (I := I) (fun _ => 1) u (fun w => ¬stableTrip m σ d u w) ≤ rushRate I m σ :=
  unprepared h hm hu hc ht hd

end AH.Census.Group.Heat.Motion
