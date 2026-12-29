module

public import Pairing.ShadeJump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two distinct paid jump times with the exponential endpoint weight -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem two_paid {V : Type} [Fintype V] {P : B → V → ℝ} {f : V → ℝ} {a d : ℝ}
    {b c : B} (h : b ≠ c) (hp : ∀ i v, 0 ≤ P i v) (hf : ∀ v, 0 ≤ f v)
    (ha : 0 ≤ a) (he : ∑ v, f v * P b v ≤ a * ∑ v, P b v)
    (hd : ∑ v, f v * P c v ≤ d * ∑ v, P c v) :
    ∑ w : B → V, f (w b) * f (w c) * ∏ i, P i (w i) ≤
      a * d * ∑ w : B → V, ∏ i, P i (w i) := by
  let p (i : B) (v : V) := (if i = c then f v else 1) * P i v
  have hn (i v) : 0 ≤ p i v := mul_nonneg
    (by split; exact hf v; exact zero_le_one) (hp i v)
  have h₁ := one_paid (P := p) (f := f) (t := a) b hn hf (by simpa [p,h] using he)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (one_paid c hp hf hd) ha)
  simpa only [p,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,mul_assoc] using h₁

local notation "w₀" => (0 : I → ℝ)

theorem moves_moment (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ u m) (hs' : ∀ m, 2*d₀*u m ≤ 1) {b c : B} (hb : b ≠ c) :
    ∑ m, move (m b) * move (m c) * (run u w₀ m * excursion g q m) ≤
      debit I (u b) * debit I (u c) * price I Θ q := by
  apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (signs_le g hq hs m)
    (mul_nonneg (move_nn _) (move_nn _))).trans
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have hh (a : I → Bool) : ∑ m, move (m b) * move (m c) * run u (wind q a) m ≤
      debit I (u b) * debit I (u c) * Real.exp (Θ*cost (wind q a)) :=
    (two_paid (P := fun i => tilt (u i) (wind q a)) hb
      (fun _ _ => mul_nonneg (poisson_nn (hs _) _) (Real.exp_pos _).le) move_nn
      (debit_nn _ (hs b)) (move_price (wind_le hq hq' a) (hs b))
      (move_price (wind_le hq hq' a) (hs c))).trans
        (mul_le_mul_of_nonneg_left (mgf (wind_le hq hq' a) hs hs')
          (mul_nonneg (debit_nn _ (hs b)) (debit_nn _ (hs c))))
  apply (sum_le_sum fun a _ => hh a).trans_eq
  simp only [cost_wind,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,price]
  ring

end AH.Census.Group.Heat.Motion
