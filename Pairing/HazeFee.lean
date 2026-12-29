module

public import Pairing.HazeCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mixed-difference decay needed before any requested witness radius is known -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

namespace Layout
variable {M} (L : M.Layout d k) {b : ℝ}

def budget (b a : ℝ) := a / b^2

def flags (ha : 0 ≤ a) (hb : 0 < b)
    (hn : ∀ x r, ((L.namesAt x (2*r)).card:ℝ) ≤ b^(r+1))
    (h₀ : ∀ e, 0 ≤ M.a e)
    (hf : ∀ e, 2*M.a e ≤ budget b a ^ (L.span e + 1)) : M.FlagsAt d a where
  span := L.span
  nn := h₀
  cost s := by
    have he (e) (he : e ∈ M.watch L.span s) : 2*M.a e ≤ budget b a ^ Veil.rad s := by
      simpa only [(M.watches.mp he).1,Veil.rad] using hf e
    refine le_trans (sum_le_sum he) ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (L.count hn s)
      (pow_nonneg (div_nonneg ha (sq_nonneg b)) _)) ?_
    rw [← mul_pow,budget,mul_div_cancel₀ _ (by positivity : b^2 ≠ 0)]
  close := L.close

end Layout
end Deck
end AH.Fibre
