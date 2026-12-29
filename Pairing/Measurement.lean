module

public import Pairing.GaugeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single physical occupation measurement in the full Fock basis -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH.Swarm
open GibbsTrace

variable {X : Type} [Fintype X] {A : Op X} (β : ℝ)

def prob (A : Op X) (β : ℝ) (P : Fock X → Prop) :=
  ∑ i, if P i then Gibbs A β i i else 0

theorem prob_nn (ha : A.IsSymm) (i : Fock X) : 0 ≤ Gibbs A β i i := by
  let B := (1/2 : ℝ) • (-β) • A
  have hb : (exp B)ᵀ = exp B := ((ha.smul (-β)).smul (1/2:ℝ)).exp.eq
  have he : thermal A β = (exp B)ᵀ * exp B := by rw [hb,exp_half]; rfl
  rw [Gibbs,Matrix.smul_apply,smul_eq_mul,he,Matrix.mul_apply]
  exact mul_nonneg (inv_nonneg.mpr (total_pos ha.eq β).le) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem mgf_eq (A : Op X) (v : X → ℝ) :
    mgf A β v = ∑ i, Real.exp (potential v i) * Gibbs A β i i := by
  simp only [mgf,TimeGauge.weight,gaugeUnit,trace,diag_apply,diagonal_mul,
    Gibbs,Matrix.smul_apply,smul_eq_mul,Finset.sum_div]
  apply sum_congr rfl; intro i _
  rw [div_eq_mul_inv]; ring

theorem charge_bit (v : X → ℝ) (i : Fock X) :
    potential v i = ∑ x, v x * ((if i.1 x then (1:ℝ) else 0)+(if i.2 x then 1 else 0)) := by
  simp only [potential,charge,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]

theorem monotone (ha : A.IsSymm) {u v : X → ℝ} (h : ∀ x, u x ≤ v x) :
    mgf A β u ≤ mgf A β v := by
  rw [mgf_eq,mgf_eq]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (prob_nn β ha _)
  rw [Real.exp_le_exp,charge_bit,charge_bit]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x)
    (by split_ifs <;> norm_num)

theorem tail {P : Fock X → Prop} (ha : A.IsSymm) {v : X → ℝ} {s r : ℝ}
    (h : ∀ i, P i → s ≤ potential v i) (he : mgf A β v ≤ Real.exp r) :
    prob A β P ≤ Real.exp (r-s) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm,prob,Finset.mul_sum]
  apply le_trans _ he
  rw [mgf_eq]
  apply sum_le_sum
  intro i _
  split
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h _ ‹_›)) (prob_nn β ha _)
  rw [mul_zero]
  exact mul_nonneg (Real.exp_pos _).le (prob_nn β ha _)

private theorem exponential {Y : Type} [Fintype Y] {p : ℝ} (q : Y → ℝ)
    (h : Fintype.card Y * p ≤ ∑ y, q y) :
    Fintype.card Y * Real.exp p ≤ ∑ y, Real.exp (q y) := by
  have he (y : Y) : (q y-p+1)*Real.exp p ≤ Real.exp (q y) := by
    rw [← le_div_iff₀ (Real.exp_pos p),← Real.exp_sub]
    exact Real.add_one_le_exp _
  apply le_trans _ (sum_le_sum fun y _ => he y)
  rw [← Finset.sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (Real.exp_pos _).le

theorem average {Y : Type} [Fintype Y] [Nonempty Y] (ha : A.IsSymm)
    {v : X → ℝ} {p : Y → X → ℝ} {r : ℝ}
    (h : ∀ x, Fintype.card Y * v x ≤ ∑ y, p y x)
    (he : ∀ y, mgf A β (p y) ≤ Real.exp r) :
    mgf A β v ≤ Real.exp r := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Y:ℝ) by positivity)
  apply le_trans _ ((sum_le_sum (s := univ) fun y _ => he y).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))
  simp only [mgf_eq,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_le_sum
  intro i _
  rw [← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prob_nn β ha _)
  apply exponential
  simp only [charge_bit,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h _) (by split_ifs <;> norm_num)

end AH.Swarm
