module

public import Pairing.MotionError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Cancelling the first-order phase against an integer target displacement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

def slope (z : ℂ) := (z-conj z)/2

theorem slope_zero (z : ℂ) : (slope z).re = 0 := by simp [slope]

theorem slope_norm (z : ℂ) : ‖slope z‖ = |z.im| := by
  have h : slope z = (z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [slope]
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem slope_unit (z : ℂ) : ‖Complex.exp (slope z)‖ = 1 := by
  rw [Complex.norm_exp,slope_zero,Real.exp_zero]

theorem slope_error {z : ℂ} (h : ‖z‖ = 1) :
    ‖Complex.exp (slope z) - z‖ ≤ 2 * ‖z-1‖^2 := by
  have hs : ‖slope z‖ ≤ 1 := by rw [slope_norm]; exact (Complex.abs_im_le_norm z).trans h.le
  have ht : ‖slope z‖ ≤ ‖z-1‖ := by
    rw [slope_norm]
    simpa using Complex.abs_im_le_norm (z-1)
  have he : 1 + slope z - z = ((‖z-1‖^2 / 2 : ℝ) : ℂ) := by
    rw [slope,Complex.ofReal_div,Complex.ofReal_ofNat]
    linear_combination - (modesum h)/2
  rw [show Complex.exp (slope z)-z = Complex.exp (slope z)-1-slope z+(1+slope z-z) by ring,he]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖z-1‖^2 / 2)]
  linarith only [Complex.norm_exp_sub_one_sub_id_le hs,pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg ‖z-1‖]

theorem zpow_error {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (v : ℤ) :
    ‖z^v - w^v‖ ≤ |(v:ℝ)| * ‖z-w‖ := by
  have hp (m : ℕ) : ‖z^m-w^m‖ ≤ (m:ℝ)*‖z-w‖ := by
    simpa only [prod_const,sum_const,card_range,nsmul_eq_mul] using
      contractions (range m) (f := fun _ => z) (g := fun _ => w) (fun _ => hz.le) (fun _ => hw.le)
  cases v with
  | ofNat n => simpa using hp n
  | negSucc n =>
    have hn : ∀ a : ℂ, ‖a‖ = 1 → a^Int.negSucc n = conj (a^(n+1)) := by
      intro a ha
      rw [zpow_negSucc,Complex.inv_eq_conj (by rw [norm_pow,ha,one_pow])]
    rw [hn z hz,hn w hw,← map_sub,Complex.norm_conj]
    simpa only [Int.cast_negSucc,← Nat.cast_succ,abs_neg,Nat.abs_cast] using hp (n+1)

end AH.Census.Group.Heat.Motion
