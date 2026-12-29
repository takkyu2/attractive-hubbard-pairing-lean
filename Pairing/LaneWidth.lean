module

public import Pairing.LaneRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a clash against a guaranteed mass in either sector -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

def units (b : ℝ) (s : Option Bool) := if s = none then b else b^2

theorem units_pos (hb : 0 < b) (s : Option Bool) : 0 < units b s := by
  unfold units; split <;> positivity

omit [Fintype I] [Fintype Y] in
theorem conditional [Nonempty X] (hb : 0 < b) (hc : 0 < c) (hq : 0 ≤ q)
    {i : I} {y : Pick Y} {D : X → Prop} [DecidablePred D]
    (h : ∀ x, 0 ≤ W i y x)
    (hl : c/units b y.s ≤ ∑ x, W i y x)
    (hu : (∑ x, if D x then W i y x else 0) ≤ q*c/units b y.s) :
    (∑ x, if D x then Roll.draw (W i y) x else 0) ≤ q := by
  refine event_draw h ((div_pos hc (units_pos hb _)).trans_le hl).ne' D (hu.trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl hq

omit [Fintype I] [Fintype Y] [Fintype R] in
theorem safe [Nonempty X] (hb : 0 < b) (hc : 0 < c) (hq : 0 ≤ q)
    (h : ∀ i y x, 0 ≤ W i y x)
    (hl : ∀ e a a', (a,a') ∈ g.menu e →
      c/units b a.s ≤ ∑ x, W (g.left e) a x)
    (hr : ∀ e a a', (a,a') ∈ g.menu e →
      c/units b a'.s ≤ ∑ x, W (g.right e) a' x)
    (hu : ∀ e a a', (a,a') ∈ g.menu e → ∀ y,
      (∑ x, if g.fee e a a' x y ≠ 1 then W (g.left e) a x else 0) ≤ q*c/units b a.s)
    (hv : ∀ e a a', (a,a') ∈ g.menu e → ∀ x,
      (∑ y, if g.fee e a a' x y ≠ 1 then W (g.right e) a' y else 0) ≤ q*c/units b a'.s) :
    g.Safe (fun i a => Roll.draw (W i a)) q := by
  intro e a a' he
  exact ⟨fun y => conditional hb hc hq (D := fun x => g.fee e a a' x y ≠ 1)
    (h _ _) (hl e a a' he) (hu e a a' he y),
    fun x => conditional hb hc hq (D := fun y => g.fee e a a' x y ≠ 1)
    (h _ _) (hr e a a' he) (hv e a a' he x)⟩

end AH.Fibre.Lane
