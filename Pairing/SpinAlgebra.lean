module

public import Pairing.History
public import Pairing.Incident
public import Pairing.Pressure
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! # Spin Ward identity without a choice of spin basis for the Gibbs state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
namespace AH.Wire
open GibbsTrace

section General
variable {ι : Type} [Fintype ι] {K J : SqR ι}

theorem ad_zero {A B : SqR ι} (h : Commute A B) : ad A B = 0 := sub_eq_zero.mpr h.eq

theorem ad_sum_right {α : Type} (R : SqR ι) (s : Finset α) (f : α → SqR ι) :
    ad R (∑ x ∈ s, f x) = ∑ x ∈ s, ad R (f x) := by
  simp only [ad, Finset.mul_sum, Finset.sum_mul, sum_sub_distrib]

theorem ad_add_right (R A B : SqR ι) : ad R (A+B) = ad R A + ad R B := by
  unfold ad; noncomm_ring

theorem ad_smul_right (R : SqR ι) (r : ℝ) (A : SqR ι) :
    ad R (r • A) = r • ad R A := by
  rw [ad,ad,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem ad_t (A B : SqR ι) : (ad A B)ᵀ = - ad Aᵀ Bᵀ := by
  rw [ad,ad,transpose_sub,transpose_mul,transpose_mul,neg_sub]

theorem ad_trace (A B : SqR ι) : (ad A B).trace = 0 := by
  rw [ad,trace_sub,trace_mul_comm,sub_self]

variable [DecidableEq ι]

theorem ad_bridge (h : Commute J K) (B : SqR ι) (s : ℝ) :
    ad J (bridge K B K s) = bridge K (ad J B) K s := by
  rw [bridge,bridge,ad_mul',ad_mul',ad_zero (h.smul_right s).exp_right,
    ad_zero (h.smul_right (1-s)).exp_right,zero_mul,zero_add,mul_zero,add_zero]

theorem ward (h : Commute J K) (A B : SqR ι) (s : ℝ) :
    (bridge K (ad J B) K s * A).trace = -(bridge K B K s * ad J A).trace := by
  have e := ad_trace J (bridge K B K s * A)
  rw [ad_mul',ad_bridge h,trace_add] at e
  exact eq_neg_of_add_eq_zero_left e

end General
variable {X I : Type} [Fintype X]

def rotation (X : Type) [Fintype X] (s r : Bool) := ∑ x : X, (c s x)ᵀ * c r x
def up (X : Type) [Fintype X] := rotation X false true
def spinHop (x y : X) := hop false x y - hop true x y

theorem rotation_t (s r : Bool) : (rotation X s r)ᵀ = rotation X r s := by
  simp only [rotation,transpose_sum,transpose_mul,transpose_transpose]

theorem rotation_c (s r u : Bool) (x : X) :
    ad (rotation X s r) (c u x) = if u = s then -c r x else 0 := by
  rw [rotation,ad_sum,sum_eq_single_of_mem x (mem_univ _)]
  · have h := eq_neg_of_add_eq_zero_left (c_anti r u x x)
    have k := eq_sub_of_add_eq (c_car u s x x)
    rw [ad,mul_assoc,h,← mul_assoc (c u x),k,Matrix.sub_mul,mul_neg,← mul_assoc]
    simp only [and_true]
    split <;> simp
    abel
  intro y _ hy
  have h := eq_neg_of_add_eq_zero_left (c_anti r u y x)
  have k := eq_sub_of_add_eq (c_car u s x y)
  rw [ad,mul_assoc,h,← mul_assoc (c u x),k,ite_eq_right (by simp [hy.symm]),zero_sub,
    neg_mul,mul_neg,← mul_assoc,sub_self]

theorem rotation_ct (s r u : Bool) (x : X) :
    ad (rotation X s r) (c u x)ᵀ = if u = r then (c s x)ᵀ else 0 := by
  apply transpose_inj.mp
  rw [ad_t,rotation_t,transpose_transpose,rotation_c]
  split <;> simp

theorem ad_hop_up (x y : X) : ad (up X) (hop false x y) = -raising x y := by
  simp [up,hop,ad_mul',rotation_c,rotation_ct,raising]
theorem ad_hop_down (x y : X) : ad (up X) (hop true x y) = raising x y := by
  simp [up,hop,ad_mul',rotation_c,rotation_ct,raising]
theorem ad_spinHop (x y : X) : ad (up X) (spinHop x y) = (-2:ℝ) • raising x y := by
  rw [spinHop,ad_sub',ad_hop_up,ad_hop_down]
  module
theorem ad_raise_t (x y : X) : ad (up X) (raising y x)ᵀ = spinHop x y := by
  simp [up,raising,ad_mul',rotation_c,rotation_ct,spinHop,hop,sub_eq_add_neg]

theorem ad_pair (x : X) : ad (up X) (pair x x) = 0 := by
  have h : ad (up X) (b x) = 0 := by simp [up,b,ad_mul',rotation_c,c_nil]
  have ht : ad (up X) (b x)ᵀ = 0 := by
    have he := congrArg Matrix.transpose (c_nil false x)
    rw [transpose_mul,transpose_zero] at he
    simp [up,b,ad_mul',rotation_ct,he]
  rw [pair,ad_mul',h,ht,mul_zero,zero_mul,zero_add]

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ : ℝ)

theorem commutes_up : Commute (up X) (H δ t U μ) := by
  have hn (x : X) : ad (up X) (num false x + num true x) = 0 := by
    change ad _ (hop false x x + hop true x x) = _
    rw [ad_add_right,ad_hop_up,ad_hop_down,neg_add_cancel]
  apply sub_eq_zero.mp
  change ad _ _ = 0
  simp only [H,ad_sub',ad_smul_right,kinetic,N,double,num_eq,ad_sum_right,hn,ad_pair,
    ad_add_right,ad_hop_up,ad_hop_down,neg_add_cancel,sum_const_zero,smul_zero,sub_self]

theorem spin_ward (β s : ℝ) (x y z w : X) :
    (bridge ((-β) • H δ t U μ) (spinHop z w) ((-β) • H δ t U μ) s * spinHop x y).trace =
      2 * (bridge ((-β) • H δ t U μ) (raising w z)ᵀ ((-β) • H δ t U μ) s * raising x y).trace := by
  have e := ward ((commutes_up δ t U μ).smul_right (-β)) (spinHop x y) (raising w z)ᵀ s
  rw [ad_raise_t,ad_spinHop,Matrix.mul_smul,trace_smul,smul_eq_mul,neg_mul,neg_neg] at e
  exact e

end AH.Wire
