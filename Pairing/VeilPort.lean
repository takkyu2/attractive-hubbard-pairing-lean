module

public import Pairing.VeilPick
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The distance for local reads when the two specified sites are identified -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable (u : Bool → C)

def port (d : C → C → ℕ) (u : Bool → C) (x : C) := min (d x (u false)) (d x (u true))
def route (d : C → C → ℕ) (u : Bool → C) (x y : C) :=
  min (d x y) (port d u x + port d u y)

theorem direct (d : C → C → ℕ) (x y : C) : route d u x y ≤ d x y := min_le_left ..

theorem Measure.port_step (h : Measure d) (x y : C) :
    port d u x ≤ d x y + port d u y := by
  have hv := h.tri x y (u false)
  have hw := h.tri x y (u true)
  unfold port
  omega

theorem Measure.route (h : Measure d) : Measure (Veil.route d u) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y z => ?_⟩
  · simp [Veil.route,h.self]
  · rw [Veil.route,Veil.route,h.symm,add_comm]
  have ha := h.port_step u x y
  have hb := h.port_step u z y
  rw [h.symm z y] at hb
  have hc := h.tri x y z
  unfold Veil.route
  omega

theorem pins (h : Measure d) (b b' : Bool) : route d u (u b) (u b') = 0 := by
  cases b <;> cases b' <;> simp [route,port,h.self]

theorem sides (h : Measure d) {z : C} {b : Bool} :
    route d u z (u b) = port d u z := by
  cases b <;> unfold route port <;> rw [h.self] <;> omega

end AH.Veil
