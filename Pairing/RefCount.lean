module

public import Pairing.DuhamelOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

/-!
# Bounding the number of pairs of the hard-core reference

A one-step comparison suffices. The trace feedback is at most the
one-body row mass times the expected number of pairs.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace AH.Walk
open GibbsTrace

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
variable (δ : I → X) {τ : ℝ} (z r : ℝ)
local notation "R₀" => refHam δ τ z r

theorem residual_nn (hτ : 0 ≤ τ) (x : X) :
    Entries (residual (B δ τ z) (-R₀) q x) := by
  have he : ad (-R₀) (q x) = -ad R₀ (q x) := by rw [ad,ad,neg_mul,mul_neg,neg_sub]; abel
  rw [residual,he,ref_comm,neg_sub,add_sub_cancel]
  exact ((siteN_pos _).mul (Entries.sum _ fun _ _ => q_pos _)).smul hτ

theorem one_step (hτ : 0 ≤ τ) (x : X) :
    ev R₀ 1 (pair x x) ≤ ∑ y, exp (B δ τ z) x y * ev R₀ 1 (q y * (q x)ᵀ) := by
  have h := trace_comparison (B_metzler δ τ z hτ) (ref_metzler δ τ z r hτ)
    (residual_nn δ z r hτ) x (q_pos x).t
  rw [trace_mul_cycle,trace_mul_comm _ (exp _),q_number] at h
  have hp := total_pos (ref_symm δ τ z r).eq 1
  simp only [ev_eq,← mul_div_assoc,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hp.le
  simp only [thermal,neg_one_smul, mul_assoc] at h ⊢
  exact h

omit [AddCommGroup X] in
theorem q_schwarz {A : Op X} (ha : A.IsSymm) (x y : X) :
    ev A 1 (q y * (q x)ᵀ) ≤
      (ev A 1 (pair x x) + ev A 1 (pair y y))/2 + (if x = y then 1 else 0) := by
  have he := ev_square ha 1 (q x - q y)
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,q_number,q_number,
    ev_sub,ev_sub,ev_sub,← ev_t ha 1 ((q y)ᵀ * q x),transpose_mul,transpose_transpose] at he
  have h := congrArg (ev A 1) (q_commutator y x)
  rw [ev_sub] at h
  by_cases hxy : x = y
  · subst y
    have hn : 0 ≤ ev A 1 (siteN x) := by
      rw [siteN,ev_add]
      exact add_nonneg (ev_square ha _ (c false x)) (ev_square ha _ (c true x))
    rw [ite_eq_left rfl,ev_sub,ev_one ha,q_number] at h
    rw [ite_eq_left rfl]
    linarith
  rw [ite_eq_right (Ne.symm hxy), show ev A 1 0 = 0 by simp [ev]] at h
  rw [ite_eq_right hxy]
  linarith

theorem feedback (τ : ℝ) (p : X → ℝ) :
    (∑ x, ∑ y, exp (B δ τ z) x y * ((p x+p y)/2 + if x = y then 1 else 0)) =
    Real.exp (-z) * (∑ x, p x) + (exp (B δ τ z)).trace := by
  let T := exp (B δ τ z)
  have he (x y : X) : T x y * ((p x+p y)/2 + if x = y then 1 else 0) =
      T x y * (p x/2) + T x y * (p y/2) + (if x = y then T x y else 0) := by
    split <;> ring
  have h₁ : (∑ x, ∑ y, T x y * (p x/2)) = Real.exp (-z) * (∑ x, p x) / 2 := by
    simp only [T,← Finset.sum_mul,B_mass,← Finset.mul_sum,← Finset.sum_div,mul_div_assoc]
  have h₂ : (∑ x, ∑ y, T x y * (p y/2)) = Real.exp (-z) * (∑ x, p x) / 2 := by
    rw [sum_comm]
    simp only [T,← Finset.sum_mul,B_col,← Finset.mul_sum,← Finset.sum_div,mul_div_assoc]
  change (∑ x, ∑ y, T x y * ((p x+p y)/2 + if x = y then 1 else 0)) = _
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,h₁,h₂]
  rw [add_halves]; rfl

theorem pair_trace (hτ : 0 ≤ τ) (hz : 1 ≤ z) :
    ev R₀ 1 (double X) ≤ 2 * (exp (B δ τ z)).trace := by
  have ha := ref_symm δ τ z r
  have he := (B_metzler δ τ z hτ).exp_entries
  have hw := sum_le_sum (s := univ) fun x _ =>
    (one_step δ z r hτ x).trans (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (q_schwarz ha x y) (he x y))
  have hl : Real.exp (-z) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hz,Real.add_one_le_exp z])
  have hd : ev R₀ 1 (double X) = ∑ x, ev R₀ 1 (pair x x) := by simp only [double,num_eq,ev_sum]
  rw [feedback,← hd] at hw
  have h₀ : 0 ≤ ev R₀ 1 (double X) := by rw [hd]; exact sum_nonneg fun x _ => ev_square ha 1 (b x)
  linarith only [hw,mul_le_mul_of_nonneg_right hl h₀]

end AH.Walk
