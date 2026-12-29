module

public import Pairing.Renewal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A centered additive functional for the random sum of squared gap lengths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {m : ℕ} {p : ℝ}

theorem E_add (p : ℝ) (f g : Bits m → ℝ) :
    E p (fun x => f x + g x) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]

theorem E_mul (p c : ℝ) (f : Bits m → ℝ) :
    E p (fun x => c*f x) = c * E p f := by
  simp only [E,Finset.mul_sum,mul_left_comm c]

theorem run_mean (_hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    E p (fun x : Bits m => p*run x) ≤ 1 := by
  induction m with
  | zero => simp [E,run]
  | succ m ih =>
    rw [recurse]
    have he (x : Bits m) : p*(p*run (cons true x))+(1-p)*(p*run (cons false x)) =
        p+(1-p)*(p*run x) := by
      simp; ring
    simp_rw [he]
    rw [E_linear]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp')]

theorem run_square (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    E p (fun x : Bits m => (p*run x)^2) ≤ 2 := by
  induction m with
  | zero => simp [E,run]
  | succ m ih =>
    rw [recurse]
    have he (x : Bits m) : p*(p*run (cons true x))^2+(1-p)*(p*run (cons false x))^2 =
        p^2 + (2*p*(1-p)*(p*run x)+(1-p)*(p*run x)^2) := by
      simp; ring
    simp_rw [he]
    rw [E_add,E_const,E_add,E_mul,E_mul (c := 1-p)]
    linarith only [sq_nonneg p,mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left (run_mean hp hp' m)
        (mul_nonneg (by positivity : 0 ≤ 2*p) (sub_nonneg.mpr hp'))]

def mart (p : ℝ) (x : Bits m) := p*(p*power x - m*(2-p)+2*(1-p)*run x)

theorem centered (p : ℝ) (x : Bits m) :
    p*mart p (cons true x)^2+(1-p)*mart p (cons false x)^2 =
      mart p x ^ 2 + 4*p*(1-p)*(p*run x)^2 := by
  have he : mart p (cons true x) = mart p x - 2*(1-p)*(p*run x) := by
    simp [mart,power_step]; ring
  have hf : mart p (cons false x) = mart p x + 2*p*(p*run x) := by
    simp [mart,power_step]; ring
  rw [he,hf]
  ring

theorem quadratic (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    E p (fun x : Bits m => mart p x ^ 2) ≤ 8*m*p := by
  induction m with
  | zero => simp [E,mart,run,power,runs,closed]
  | succ m ih =>
    rw [recurse]
    simp_rw [centered]
    rw [E_add,E_mul,Nat.cast_add,Nat.cast_one]
    linarith only [ih,sq_nonneg p,mul_le_mul_of_nonneg_left (run_square hp hp' m)
      (mul_nonneg (by positivity : 0 ≤ 4*p) (sub_nonneg.mpr hp'))]

theorem deviation (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    E p (fun x : Bits m => (p^2*power x - m*p*(2-p))^2) ≤ 16*m*p+16 := by
  have he (x : Bits m) : (p^2*power x - m*p*(2-p))^2 ≤
      2*mart p x ^ 2 + 8*(p*run x)^2 := by
    have hh : (1-p)^2 ≤ 1 := by nlinarith
    have hs := mul_le_mul_of_nonneg_right hh (sq_nonneg (p*run x))
    unfold mart
    linarith only [hs,sq_nonneg (p^2*power x - m*p*(2-p) + 4*(1-p)*(p*run x))]
  apply le_trans (E_mono p hp hp' he)
  rw [E_add,E_mul,E_mul (c := 8)]
  linarith only [run_square hp hp' m,quadratic hp hp' m]

end AH.Renewal
