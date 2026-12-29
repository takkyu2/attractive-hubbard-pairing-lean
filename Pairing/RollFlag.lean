module

public import Pairing.RollSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact nonnegative expansion of a many-body multiplier with exponentially rare reads -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] {p : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
    {U : Finset I → ℝ} {S : Finset I}

def bonus (a g : ℝ) (b : Bool) :=
  if b then Real.exp g - Real.exp (-a) else Real.exp (-a)

def ticket (a g : ℝ) (b : Bool) :=
  if b then 1 - Real.exp (-a-g) else Real.exp (-a-g)

theorem bonus_eq (a g : ℝ) (b : Bool) : bonus a g b = Real.exp g * ticket a g b := by
  have he : Real.exp g * Real.exp (-a-g) = Real.exp (-a) := by
    rw [← Real.exp_add,show g + (-a-g) = -a by ring]
  unfold bonus ticket
  split <;> simp [mul_sub,he]

theorem ticket_nn {a g : ℝ} (h : |g| ≤ a) (b : Bool) : 0 ≤ ticket a g b := by
  unfold ticket
  split
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [(abs_le.mp h).1]))
  exact (Real.exp_pos _).le

theorem ticket_bound {a g : ℝ} (h : |g| ≤ a) : ticket a g true ≤ 2*a := by
  rw [ticket,ite_eq_left rfl]
  linarith only [(abs_le.mp h).2,Real.add_one_le_exp (-a-g)]

variable (p d a U)
def odds (e : I × I) : Bool → ℝ := ticket (a e) (term p d U e)
def prize (z : I × I → Bool) := ∏ e, bonus (a e) (term p d U e) (z e)

theorem dice (h : Bounded a U) : Dice (odds p d a U) where
  nn e := ticket_nn (h.part p d e)
  full e := by simp [odds,ticket]

theorem chance (h : Bounded a U) (e : I × I) : odds p d a U e true ≤ 2*a e :=
  ticket_bound (h.part p d e)

theorem prize_eq (hp : Injective p) (hd : ∀ i, Injective (d i)) (z : I × I → Bool) :
    prize p d a U z = Real.exp (U univ - U ∅) * law (odds p d a U) z := by
  simp only [prize,bonus_eq,prod_mul_distrib,← Real.exp_sum,total hp hd,law,odds]

theorem all_dice {α : Type} [Fintype α] [DecidableEq α] {p : α → Bool → ℝ}
    (h : Dice p) : (∑ f, law p f) = 1 := by
  rw [show law p = (fun f => ∏ i, p i (f i)) from rfl,← Fintype.prod_sum]
  simp only [h.full,prod_const_one]

theorem prizes (hp : Injective p) (hd : ∀ i, Injective (d i)) (h : Bounded a U) :
    ∑ z, prize p d a U z = Real.exp (U univ - U ∅) := by
  simp only [prize_eq p d a U hp hd,← mul_sum]
  rw [all_dice (dice p d a U h),mul_one]

end AH.Roll
