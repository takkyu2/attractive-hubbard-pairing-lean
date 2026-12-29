module

public import Pairing.StrongWindow
public import Pairing.CropJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform upper scales for the buffer against trajectories leaving the observed region -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Veil

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "x₀" => (m:ℝ)
local notation "y₀" => Real.sqrt x₀

structure Buffer (m : ℕ) (w : ℝ) : Prop where
  size : 32 ≤ (m:ℝ)
  large : Real.sqrt (m:ℝ) ≤ w
  top : w ≤ Real.exp (6*m)

theorem buffer_ready (h : zone m (v*w)) (hv : 0 < v) (hv' : v ≤ 1)
    (hm : 32 ≤ x₀) (hl : v⁻¹ ≤ Real.exp x₀) : Buffer m w := by
  have hw : 0 < w := pos_of_mul_pos_right h.positive hv.le
  refine ⟨hm,?_,?_⟩
  · have ht := Real.add_one_le_exp (4*x₀)
    refine le_trans ?_ (h.1.trans (mul_le_of_le_one_left hw.le hv'))
    have hs : y₀ ≤ x₀ := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith,by nlinarith only [hm]⟩
    linarith only [hm,ht,hs]
  have hu := mul_le_mul hl h.2 h.positive.le (Real.exp_pos _).le
  rwa [inv_mul_cancel_left₀ hv.ne',← Real.exp_add,show x₀+5*x₀=6*x₀ by ring] at hu

namespace Buffer
variable (h : Buffer m w)
include h

theorem unit : 1 ≤ x₀ := by linarith only [h.size]

theorem one : 1 ≤ w := (sqrt_above (by linarith only [h.unit])).trans h.large

theorem pos : 0 < w := zero_lt_one.trans_le h.one

theorem tilt : 0 ≤ y₀/w ∧ y₀/w ≤ 1 :=
  ⟨div_nonneg (Real.sqrt_nonneg _) h.pos.le,(div_le_one h.pos).mpr h.large⟩

theorem far : 1 < 256*w*y₀ :=
  lt_of_lt_of_le (by linarith only [h.one] : (1:ℝ) < 256*w)
    (le_mul_of_one_le_right (by have := h.pos; positivity)
      (sqrt_above (by linarith only [h.unit])))

end Buffer

end AH.Census.Group.Heat.Motion
