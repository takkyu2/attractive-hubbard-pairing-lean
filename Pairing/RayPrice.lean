module

public import Pairing.RayWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single exponent for exponential intersections on every cubic torus -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

def rate := 1 / (4802^2 * (2*(64*(2*budget)+1)))

theorem rate_pos : 0 < rate := by
  have := budget_nn
  unfold rate; positivity

theorem close_swap (B C : Finset (Cell n)) : closeSum B C = closeSum C B := by
  unfold closeSum nearby
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [reverse]

variable {Y : Sample w → ℕ → Cell n} {B : Sample w → Finset (Cell n)}

theorem Film.price (h : Film Y) (hb : ∀ o, Tube w (Y o) (B o)) :
    fair (Sample w) (fun o' => fair (Sample w) (fun o =>
      Real.exp (rate * closeSum (B o') (B o)))) ≤ 2 := by
  have hr := rate_pos
  have hp := budget_nn
  have hc : rate * 4802^2 * (64*(2*budget)) ≤ 1/2 := by
    have he : rate * (4802^2 * (2*(64*(2*budget)+1))) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine le_trans ?_ ((fair (Sample w)).const (2:ℝ)).le
  refine Mean.mono _ fun o' => le_trans ?_ ((h.test o').moment (by positivity) hc)
  refine Mean.mono _ fun o => Real.exp_le_exp.mpr ?_
  rw [close_swap,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hb o).close (hb o')).trans ?_) hr.le
  exact mul_le_mul_of_nonneg_left
    (both (F := fun j => level w (Y o') (Y o j)) (fun j hj => (level_bound (h.axis o o' j hj)).1))
    (by norm_num)

end AH.Cubic.RayPath
