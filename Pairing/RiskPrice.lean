module

public import QXY.PositiveGain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Leaving room for large initial witnesses in the multiscale moment bound -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

def baseFee (j : ℕ) := price j / 4
def fine (j : ℕ) := ((2:ℝ)^(640+200*j))⁻¹

theorem base_pos (j : ℕ) : 0 < baseFee j := div_pos (price_pos _) (by norm_num)
theorem fine_pos (j : ℕ) : 0 < fine j := by unfold fine; positivity

set_option exponentiation.threshold 650 in
theorem fine_start : rare + fine 0 ≤ baseFee 0 := by
  norm_num [rare,fine,baseFee,price]

theorem fine_step {k : ℕ} (hk : k ≤ (2*horizon j+1)^2) :
    (rare+k)*fine (j+1) ≤ price (j+1)/16 := by
  have ha : (k:ℝ) ≤ 2^(48+26*j) := by exact_mod_cast hk.trans (square_size j)
  have hb : rare + k ≤ 2^(49+26*j) := by
    rw [show 49+26*j = 48+26*j+1 by omega,pow_succ]
    linarith [rare_small,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 48+26*j)]
  refine (mul_le_mul_of_nonneg_right hb (fine_pos _).le).trans ?_
  rw [fine,price,← div_eq_mul_inv,div_eq_mul_inv (_⁻¹:ℝ),← mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (16:ℝ) = 2^4 by norm_num,← pow_add,← pow_add]
  exact pow_two_bound (by omega)

theorem budget {k : ℕ} (hk : k ≤ (2*horizon j+1)^2) :
    rare*baseFee j + k*(baseFee (lag j))^2 + (rare+k)*fine (j+1) ≤ baseFee (j+1) := by
  unfold baseFee
  linarith [two_price hk,one_price j,fine_step hk,price_pos (j+1)]

def priceOf (g : ℕ → ℝ) (Q : List (Request n)) := (Q.map (fun a => g a.1)).prod

@[simp] theorem price_nil (g : ℕ → ℝ) : priceOf (n := n) g [] = 1 := rfl
@[simp] theorem price_cons (g : ℕ → ℝ) (a : Request n) (Q : List (Request n)) :
    priceOf g (a::Q) = g a.1 * priceOf g Q := rfl

theorem credit (Q C : List (Request n)) : 0 ≤ priceOf baseFee Q * priceOf fine C := by
  have hi (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (L : List (Request n)) :
      0 ≤ priceOf g L := by
    induction L with
    | nil => exact zero_le_one
    | cons a L ih => exact mul_nonneg (hg _).le ih
  exact mul_nonneg (hi _ base_pos Q) (hi _ fine_pos C)

end AH.Risk
