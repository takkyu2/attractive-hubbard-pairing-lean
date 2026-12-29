module

public import Pairing.LocalGenerator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization of the electronic local energy cost -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

theorem transport_error {l t J n r s D V F R Q : ℝ} (hl : 0 < l)
    (hj : 0 < J) (he : J = 2*l*t) (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : |D-V| ≤ (199680*l+479232*(1000*l))*n^2*s*r)
    (hf : |F| ≤ 384*n*s*(500000*(1+n)^2*r))
    (hp : |R| ≤ 192*n*(1000*l)^2*s*r)
    (hq : |Q| ≤ 384*n*(1000*l)*(384*n*s)*r) :
    |(J*(D+l*F)-t*(R+l*Q))/J - V| ≤ 1000000000*l*(1+n)^3*s*r := by
  have hv : (J*(D+l*F)-t*(R+l*Q))/J - V =
      ((D-V) + l*F) - (R/(2*l) + Q/2) := by
    field_simp
    rw [he]
    ring
  rw [hv]
  apply (abs_sub ..).trans
  apply (add_le_add (abs_add_le ..) (abs_add_le ..)).trans
  rw [abs_mul,abs_of_pos hl,abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*l),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hf hl.le))
    (add_le_add (div_le_div_of_nonneg_right hp (by positivity))
      (div_le_div_of_nonneg_right hq (by norm_num)))).trans
  rw [show 192*n*(1000*l)^2*s*r/(2*l) = 96000000*l*n*s*r by field_simp; ring]
  linarith only [show 0 ≤ l*s*r by positivity,show 0 ≤ l*n*s*r by positivity,
    show 0 ≤ l*n^2*s*r by positivity,show 0 ≤ l*n^3*s*r by positivity]

variable {X : Type} [Fintype X] {A W T : Op X} {r s l β : ℝ}

theorem square_error (h : T.IsSymm) (ha : Bound A r) (hr : 0 ≤ r)
    (hw : Bound W s) (hs : 0 ≤ s) (hn : 0 ≤ l) (hl : l ≤ 1) (β : ℝ) :
    |ev T β ((A+l • W)ᵀ * (A+l • W)) - ev T β (Aᵀ*A)| ≤ l*(2*r*s+s^2) := by
  have e := ev_abs h (ha.transp.mul hw hr hs) β
  have f := ev_abs h (hw.transp.mul ha hs hr) β
  have g := ev_abs h (hw.transp.mul hw hs hs) β
  rw [transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.mul_smul,Matrix.smul_mul,ev_add,ev_smul]
  rw [add_assoc,add_sub_cancel_left]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hn]
  apply (add_le_add (mul_le_mul_of_nonneg_left e hn) (abs_add_le ..)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hn]
  apply (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left f hn)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hn) hn)) _).trans
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ l*s^2)]

end AH.Effective
