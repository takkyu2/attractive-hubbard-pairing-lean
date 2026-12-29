module

public import Pairing.Traffic
public import Pairing.TripGrade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measured occupations and calibration need only a fixed physical corridor -/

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

variable {x' y' : X} {w v : Word B I} {r s' : Trip X B C I}

variable [NeZero L] (g : Spectral.Grid δ L) {a R : ℝ} {G : Gauge} {b : B}

variable {z z' : X} {V : X → Prop} {T : Traffic B X} {y₀ : J → X} {q : J → Word B I}
local notation "V₁" => (fun a => inBox g Z (a-z))

omit [Fintype X] [Fintype I] [NeZero L] in
theorem plus_dir (g : Spectral.Grid δ L) (h : inBox g R (x-z)) (v : Dir I) :
    inBox g (R+1) (near δ x v - z) := by
  rw [near,add_sub_right_comm]
  exact h.add_step g (some v)

omit [Fintype X] [NeZero L]
variable {R₀ : ℝ} (hw : (solo G d u a R σ H D w)) (hu : ∀ b, 0 ≤ u b) (ht : 0 < ((∑ b, u b)))
    (hx : inBox g R₀ (x-z)) (he : (((D+H)*σ)) + R₀ + 1 ≤ Z)

include hw hu ht hx he

omit [Fintype I] in
theorem solo_region (k : ℕ) : inBox g Z (site δ d x w k - z) ∧
    ∀ a, inBox g Z (near δ (site δ d x w k) a-z) := by
  have hh := (solo_box g hw hu ht x k).join g hx (le_refl _)
  exact ⟨hh.mono g (by linarith only [he]),fun a => (plus_dir g hh a).mono g he⟩

theorem free_in [Fintype J] (hc : T.reflects δ d V₁ y₀ q) (ha : safe y₀ q δ d (paused q d) x w) :
    T.allowed δ d x w ∧ Field.bill δ u (T.field d) (trail δ d x w) = 0 :=
  ⟨hc.permitted (fun k => (solo_region g hw hu ht hx he k).1) ha,
    hc.vacant (fun k => (solo_region g hw hu ht hx he k).2) ha⟩

end Passage
end AH.Census.Group.Heat.Motion
