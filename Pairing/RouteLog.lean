module

public import Pairing.RouteCross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binomial second differences charged solely on common steps -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {m : ℕ} {l i j : ℤ} {z : E → ℤ}

theorem bend (w : Window 2 k δ) (hc : l ∈ centers m 2 k) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    coeff m l * coeff m (l+(i-j)) ≤
      Real.exp (3*δ) * (coeff m (l+i) * coeff m (l+ -j)) := by
  have hi' : |i| ≤ ((2:ℕ):ℤ) := by omega
  have hj' : |-j| ≤ ((2:ℕ):ℤ) := by rw [abs_neg]; omega
  have hd : |i-j| ≤ ((2:ℕ):ℤ) := by
    rw [abs_le] at hi hj ⊢
    omega
  have hp := w.inner hc hi'
  have hq := w.inner hc hj'
  have hr := w.inner hc hd
  have hs := w.at_center hc
  rw [← Real.log_le_log_iff (mul_pos hs hr) (mul_pos (Real.exp_pos _) (mul_pos hp hq)),
    Real.log_mul hs.ne' hr.ne',Real.log_mul (Real.exp_pos _).ne' (mul_pos hp hq).ne',
    Real.log_mul hp.ne' hq.ne',Real.log_exp]
  have h₁ := abs_le.mp (w.tangent hc hi')
  have h₂ := abs_le.mp (w.tangent hc hj')
  have h₃ := abs_le.mp (w.tangent hc hd)
  push_cast at h₂ h₃
  linarith

theorem Cross.bond (h : Cross M L A N k z p q) (w : Window 2 k δ) (e : E) :
    coeff (N e) ((z+q) e) * coeff (N e) ((z+p) e) ≤
    (if e ∈ support p ∩ support q then Real.exp (3*δ) else 1) *
    (coeff (N e) ((z+q+p) e) * coeff (N e) (z e)) := by
  by_cases hp : p e = 0
  · simp [hp]
  by_cases hq : q e = 0
  · simp [hq,mul_comm]
  rw [ite_eq_left (mem_inter.mpr ⟨on_path.mpr hp,on_path.mpr hq⟩)]
  have hb := bend w (h.one.middle hp) (h.one.unit_steps e) (h.two.unit_steps e)
  rw [show (z+q) e + (p e - q e) = (z+p) e by simp,
    show (z+q) e + -q e = z e by simp] at hb
  exact hb

def amount (N : E → ℕ) (t : E → ℤ) := ∏ e, coeff (N e) (t e)

theorem amount_nn (N : E → ℕ) (t : E → ℤ) : 0 ≤ amount N t :=
  prod_nonneg fun _ _ => Tie.coeff_nn ..

theorem amount_pos (ht : t ∈ Tie.base N) : 0 < amount N t :=
  prod_pos fun e _ => (Tie.coeff_pos ..).mpr ((Tie.within N t).mp ht e)

theorem Cross.price (h : Cross M L A N k z p q) (w : Window 2 k δ) :
    amount N (z+q) * amount N (z+p) ≤
      Real.exp (3*δ) ^ (support p ∩ support q).card * (amount N (z+q+p) * amount N z) := by
  have hh := prod_le_prod₀ (s := univ) (f := fun e => coeff (N e) ((z+q) e) * coeff (N e) ((z+p) e))
    (fun e _ => mul_nonneg (Tie.coeff_nn ..) (Tie.coeff_nn ..)) (fun e _ => h.bond w e)
  simpa only [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,amount] using hh

end AH.Route
