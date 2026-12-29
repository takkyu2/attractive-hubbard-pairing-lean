module

public import Pairing.Damping
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Eliminating off-diagonal transitions to second order -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Slow
open GibbsTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Split (D P E : SqR ι) : Prop where
  pp : P*P = P
  dp : D*P = 0
  pd : P*D = 0
  de : D*E = 1-P
  ed : E*D = 1-P

def corrector (P E A : SqR ι) := E*A*P-P*A*E

def cleared (P A : SqR ι) := A - (1-P)*A*P - P*A*(1-P)

theorem clear_left {P : SqR ι} (pp : P*P = P) (A : SqR ι) :
    P * cleared P A = P*A*P := by
  rw [cleared,Matrix.mul_sub,Matrix.mul_sub,← mul_assoc P ((1-P)*A),← mul_assoc P (1-P),
    mul_sub,mul_one,pp,sub_self,zero_mul,zero_mul,sub_zero,← mul_assoc,← mul_assoc,pp,
    mul_sub,mul_one,sub_sub_cancel]

theorem clear_right {P : SqR ι} (pp : P*P = P) (A : SqR ι) :
    cleared P A * P = P*A*P := by
  rw [cleared,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ (1-P),
    show (1-P)*P = 0 by rw [sub_mul,one_mul,pp,sub_self],mul_zero,sub_zero,mul_assoc ((1-P)*A),pp,sub_mul,one_mul,sub_mul,sub_sub_cancel]

variable {D P E : SqR ι} (s : Split D P E)
include s

theorem adjust (A : SqR ι) :
    cleared P A = A - D * corrector P E A + corrector P E A * D := by
  simp only [corrector,Matrix.mul_sub,Matrix.sub_mul,← mul_assoc,s.de,s.dp,zero_mul,sub_zero]
  rw [mul_assoc (E*A),s.pd,mul_zero,mul_assoc (P*A),s.ed,zero_sub,← sub_eq_add_neg]
  rw [cleared,sub_mul 1,Matrix.sub_mul]

def correction (P E B C : SqR ι) :=
  C + B * corrector P E B - corrector P E B * cleared P B

def effective (P E B C : SqR ι) := P*(C+B*E*B)*P

theorem retained {B : SqR ι} (h : P*B*P = 0) (C : SqR ι) :
    cleared P (correction P E B C) * P = effective P E B C := by
  have hc : P*(B*corrector P E B)*P = P*(B*E*B)*P := by
    simp only [corrector,Matrix.mul_sub,← mul_assoc,h,zero_mul,sub_zero]
    rw [mul_assoc (P*B*E*B),s.pp]
  rw [clear_right s.pp,correction,mul_sub,sub_mul,← mul_assoc P (corrector P E B),
    mul_assoc _ (cleared P B) P,clear_right s.pp,h,mul_zero,sub_zero,
    mul_add,add_mul,hc,effective,mul_add,add_mul]

theorem sector {B : SqR ι} (h : P*B*P = 0) (C : SqR ι) :
    effective P E B C * P = effective P E B C := by
  rw [← retained s h,mul_assoc,s.pp]

end AH.Slow
