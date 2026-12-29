module

public import Pairing.StrongScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A tilt on the square-root scale pays the heat bill for a crossing -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Veil

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "x₀" => (m:ℝ)
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
local notation "y₀" => Real.sqrt x₀

namespace Buffer
variable (h : Buffer m w)
local notation "q₀" => (y₀/w)
local notation "z₀" => (256*w*y₀)
local notation "p₀" => Real.exp (-(200*x₀))
local notation "e₀" => Real.exp x₀
include h

theorem fare (hd : d₁ ≤ 3) (ht : H ≤ 8*w^2) :
    H*(2*d₀*q₀^2) ≤ 48*x₀ := by
  have hi : 2*d₀ ≤ 6 := by
    have : d₀ ≤ 3 := by exact_mod_cast hd
    linarith
  refine le_trans (mul_le_mul ht (mul_le_mul_of_nonneg_right hi (sq_nonneg q₀))
    (by positivity) (by positivity)) (le_of_eq ?_)
  have hw := h.pos
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

theorem crossing (hd : d₁ ≤ 3) (ht : H ≤ 8*w^2) (hc : c ≤ e₀) :
    c*(Heat.price I H q₀ * Real.exp (-(q₀*z₀))) ≤ p₀ := by
  have hw := h.pos
  have he : q₀*z₀ = 256*x₀ := by
    rw [show q₀*z₀ = 256*y₀^2 by field_simp,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hi : (2:ℝ)^d₁ ≤ e₀ := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd).trans
    (by linarith only [Real.add_one_le_exp x₀,h.size])
  unfold Heat.price
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hi (Real.exp_le_exp.mpr (h.fare hd ht))
      (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [he,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.size]

theorem debit_le (hd : d₁ ≤ 3) (ht : H ≤ 8*w^2) : debit I H ≤ Real.exp (15*x₀) := by
  have hi : 2*d₀ ≤ 6 := by
    have : d₀ ≤ 3 := by exact_mod_cast hd
    linarith
  have hk : 6*Real.exp 1*(8*w^2) ≤ Real.exp (15*x₀) := by
    rw [show 6*Real.exp 1*(8*w^2) = 48*Real.exp 1*w^2 by ring]
    have hj : 48 ≤ Real.exp (2*x₀) := by linarith only [Real.add_one_le_exp (2*x₀),h.size]
    have hw := h.pos
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le)
      (pow_le_pow_left₀ hw.le h.top 2) (sq_nonneg _)
      (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
    linarith only [h.size]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*d₀*Real.exp 1)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
      (by positivity)).trans hk)

end Buffer

end AH.Census.Group.Heat.Motion
