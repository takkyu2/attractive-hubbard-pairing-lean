module

public import Pairing.Circuit
public import Pairing.Ordering
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local spin difference and the first-order time step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wire

variable {X I : Type} [Fintype X]

def pin (z x : X) : ℝ := if x = z then 1 else 0
def spin (z : X) (s : Fock X) := charge (pin z) s.1 + charge (-pin z) s.2

theorem spin_at (z : X) (s : Fock X) : spin z s =
    (if s.1 z then (1:ℝ) else 0) - (if s.2 z then 1 else 0) := by
  have h (b : Bits X) : charge (pin z) b = if b z then (1:ℝ) else 0 := by
    rw [charge,sum_eq_single_of_mem z (mem_univ _)]
    · simp [pin]
    intro y _ hy; simp [pin,hy]
  have e : charge (-pin z) s.2 = -charge (pin z) s.2 := by
    simp only [charge,Pi.neg_apply,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  rw [spin,e,h,h,sub_eq_add_neg]

theorem spin_values (z : X) (s : Fock X) :
    spin z s = -1 ∨ spin z s = 0 ∨ spin z s = 1 := by
  rw [spin_at]; split_ifs <;> norm_num

theorem mixed {z : X} {A B : Single X} {a b : ℝ}
    (h : Shift (charge (pin z)) A a) (k : Shift (charge (-pin z)) B b) :
    Shift (spin z) (A ⊗ₖ B) (a+b) := by
  rintro ⟨u,v⟩ ⟨w,y⟩ he
  rw [kronecker_apply] at he
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp he
  rw [← h u w ha,← k v y hb]
  simp only [spin]
  ring

theorem spin_c (z : X) (s : Bool) (x : X) :
    Shift (spin z) (c s x) (-(sign s * pin z x)) := by
  cases s
  · simpa only [sign,Bool.false_eq_true,ite_false,one_mul,add_zero] using!
      (mixed (shift_f (pin z) x) (shift_one (charge (-pin z))))
  · simpa only [sign,ite_true,neg_mul,one_mul,Pi.neg_apply,zero_add] using!
      (mixed (shift_diag (charge (pin z)) (fun a => ∏ i, sign (a i))) (shift_f (-pin z) x))

theorem spin_hop (z : X) (s : Bool) (x y : X) :
    Shift (spin z) (hop s x y) (sign s*(pin z x - pin z y)) := by
  rw [hop,mul_sub,sub_eq_add_neg]
  simpa only [neg_neg] using (spin_c z s x).transpose.mul (spin_c z s y)

def raising (x y : X) := (c false x)ᵀ * c true y

theorem spin_raising (z x y : X) : Shift (spin z) (raising x y) (pin z x+pin z y) := by
  simpa only [sign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul,neg_neg]
    using! (spin_c z false x).transpose.mul (spin_c z true y)

def stay (X : Type) [Fintype X] (U μ h : ℝ) : Op X :=
  1 + h • (U • double X + μ • N X)

theorem stay_shift (z : X) (U μ h : ℝ) : Shift (spin z) (stay X U μ h) 0 := by
  intro a b e
  by_cases eq : a = b
  · rw [eq,sub_self]
  exact False.elim (e (by
    simp [stay,N,double,num_diag,Matrix.sum_apply,eq]))

variable [AddCommGroup X] (δ : I → X)

def jump (δ : I → X) (x : X) (j : Move I) : Op X :=
  if j.2 then hop true (near δ x j.1) x else hop false x (near δ x j.1)

theorem jump_spin (x z : X) (j : Move I) :
    Shift (spin z) (jump δ x j) (pin z x - pin z (near δ x j.1)) := by
  rcases j with ⟨j,s⟩
  cases s
  · simpa only [sign,Bool.false_eq_true,ite_false,one_mul] using! spin_hop z false x (near δ x j)
  simpa only [sign,ite_true,neg_mul,one_mul,neg_sub] using! spin_hop z true (near δ x j) x

theorem jump_bound (x : X) (j : Move I) : Bound (jump δ x j) 1 := by
  rw [jump]; split <;> exact hop_bound ..

variable [Fintype I]
theorem jumps : ∑ l : X × Move I, jump δ l.1 l.2 = kinetic δ := by
  rw [Fintype.sum_prod_type]
  have he (x : X) : ∑ j : Move I, jump δ x j =
      (∑ j, hop true (near δ x j) x) + ∑ j, hop false x (near δ x j) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,jump,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib]
  simp_rw [he]
  rw [sum_add_distrib,sum_near_rev δ (hop true),sum_near δ (hop true),
    sum_near δ (hop false),kinetic,sum_add_distrib,add_comm]

def gate (t U μ h : ℝ) : Option (X × Move I) → Op X
  | none => stay X U μ h
  | some l => (h*t) • jump δ l.1 l.2

theorem gate_sum (t U μ h : ℝ) :
    (∑ j, gate δ t U μ h j) = 1 + h • (-H δ t U μ) := by
  rw [Fintype.sum_option]
  simp only [gate,← Finset.smul_sum,jumps,stay,H]
  module

end AH.Wire
