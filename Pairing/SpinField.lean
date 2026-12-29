module

public import Pairing.SpinAlgebra
public import Pairing.Response
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Moving the spin Peierls field by a lattice gradient -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
open GibbsTrace

variable {X I : Type} [Fintype X]

def twistCharge (v : X → ℝ) := ∑ z, v z • diagonal (spin z)
def fluxBond (x y : X) := spinHop x y - spinHop y x
def diaBond (x y : X) := hop false x y + hop true x y + (hop false y x + hop true y x)

theorem diag_ad {ι : Type} [DecidableEq ι] [Fintype ι]
    {v : ι → ℝ} {A : SqR ι} {d : ℝ} (h : Shift v A d) : ad (diagonal v) A = d • A := by
  ext a b
  rw [ad,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases e : A a b = 0
  · simp [e]
  rw [← h a b e]
  ring

theorem twist_hop (v : X → ℝ) (s : Bool) (x y : X) :
    ad (twistCharge v) (hop s x y) = (sign s * (v x - v y)) • hop s x y := by
  rw [twistCharge,ad_sum]
  simp only [ad_smul,diag_ad (spin_hop _ _ _ _),smul_smul,← Finset.sum_smul]
  congr 1
  simp [pin,mul_sub,sum_sub_distrib,mul_ite,mul_comm]

theorem twist_num (v : X → ℝ) (s : Bool) (x : X) : ad (twistCharge v) (num s x) = 0 := by
  change ad _ (hop s x x) = _
  rw [twist_hop,sub_self,mul_zero,zero_smul]

theorem twist_bond (v : X → ℝ) (x y : X) :
    ad (twistCharge v) (diaBond x y) = (v x - v y) • fluxBond x y := by
  simp only [diaBond,fluxBond,spinHop,ad_add_right,twist_hop,sign,Bool.false_eq_true,
    ite_true,ite_false]
  module

theorem twist_flux (v : X → ℝ) (x y : X) :
    ad (twistCharge v) (fluxBond x y) = (v x - v y) • diaBond x y := by
  simp only [diaBond,fluxBond,spinHop,ad_sub',twist_hop,sign,Bool.false_eq_true,
    ite_true,ite_false]
  module

variable [AddCommGroup X] (δ : I → X) (t : ℝ) (i : I)

def fluxOp (q : X → ℝ) := t • ∑ x, q x • fluxBond x (x + δ i)
def diaOp (q : X → ℝ) := t • ∑ x, q x • diaBond x (x + δ i)

theorem flux_one : fluxOp δ t i 1 = AH.current δ t i true := by
  simp only [fluxOp,Pi.one_apply,one_smul,fluxBond,spinHop,sum_sub_distrib,
    AH.current,ite_true,skew,forward,transpose_smul,transpose_sum,hop_t]
  module

theorem dia_one : diaOp δ t i 1 = dia δ t i := by
  simp only [diaOp,Pi.one_apply,one_smul,diaBond,sum_add_distrib,dia,forward,transpose_smul,
    transpose_sum,hop_t]
  module

theorem flux_sub (q p : X → ℝ) :
    fluxOp δ t i (q-p) = fluxOp δ t i q - fluxOp δ t i p := by
  simp only [fluxOp,Pi.sub_apply,sub_smul,sum_sub_distrib,smul_sub]

theorem dia_sub (q p : X → ℝ) :
    diaOp δ t i (q-p) = diaOp δ t i q - diaOp δ t i p := by
  simp only [diaOp,Pi.sub_apply,sub_smul,sum_sub_distrib,smul_sub]

def axial (v : X → ℝ) (q : X → ℝ) : Prop :=
  (∀ x, v (x + δ i) - v x = q x) ∧ (∀ x j, j ≠ i → v (x + δ j) = v x)

variable {δ i} {v q : X → ℝ} (h : axial δ i v q)
include h

theorem twist_current (p : X → ℝ) :
    ad (twistCharge v) (fluxOp δ t i p) = -diaOp δ t i (q*p) := by
  simp only [fluxOp,diaOp,ad_smul_right,ad_sum_right,twist_flux,Pi.mul_apply,smul_smul,
    ← smul_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← h.1 x]
  module

variable [Fintype I]

theorem twist_kinetic :
    ad (twistCharge v) (kinetic δ) = -(∑ x, q x • fluxBond x (x + δ i)) := by
  have he : kinetic δ = ∑ x, ∑ j, diaBond x (x+δ j) := by
    simp only [kinetic,Fintype.sum_prod_type,Fintype.sum_bool,diaBond,AH.dst,AH.src,
      ite_true,Bool.false_eq_true,ite_false]
  simp only [he,ad_sum_right,twist_bond,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _),← h.1 x,← neg_smul,neg_sub]
  intro j _ hj
  rw [h.2 _ _ hj,sub_self,zero_smul]

theorem twist_H (U μ : ℝ) : ad (twistCharge v) (H δ t U μ) = fluxOp δ t i q := by
  simp only [H,ad_sub',ad_smul_right,twist_kinetic h,double,N,ad_sum_right,ad_mul',
    ad_add_right,twist_num,mul_zero,zero_mul,zero_add,sum_const_zero,smul_zero,
    sub_zero,fluxOp]
  rw [neg_smul,smul_neg,neg_neg]

end AH.Wire
