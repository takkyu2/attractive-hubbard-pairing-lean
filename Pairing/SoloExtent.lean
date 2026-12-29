module

public import Pairing.FareReady
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A solo path stays in a box at every cut of its ordered clock -/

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
local notation "Θ" => (∑ b, u b)
local notation "𝔄" => solo G d u a R σ H D w
local notation "k₀" => ((D+H)*σ)

omit [Fintype X] [Fintype I] [NeZero L]
theorem solo_box (hw : 𝔄) (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ)
    (x : X) (k : ℕ) : inBox g k₀ (site δ d x w k - x) := by
  rw [site,add_sub_cancel_left]
  exact solo.position g hw hu ht (before_mem d k)

omit [AddCommGroup X] in
theorem before_single (hd : Injective d) (b : B) :
    before d (d b + 1) = insert b (before d (d b)) := by
  ext c
  simp only [before,mem_filter,mem_insert,mem_univ,true_and]
  rw [Nat.lt_succ_iff,le_iff_eq_or_lt,hd.eq_iff]

theorem site_step (hd : Injective d) (x : X) (w : Word B I) (b : B) :
    site δ d x w (d b+1) = trail δ d x w b + direction δ (w b) := by
  rw [site,before_single hd,walked,sum_insert (by simp [before]),trail,site,walked,
    add_comm (direction δ _),add_assoc]

end Passage
end AH.Census.Group.Heat.Motion
