module

public import Pairing.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two insertions between different Hamiltonians -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A D B C U R : SqR ι} {E F : ι → ℝ}

theorem mixed_form (hu : Uᵀ * U = 1) (ha : A = U * diagonal E * Uᵀ)
    (hr : Rᵀ * R = 1) (hd : D = R * diagonal F * Rᵀ) (s t : ℝ) (B C : SqR ι) :
    (thermal A t * Cᵀ * thermal D s * B).trace =
      ∑ i, ∑ k, weight (E i) t * weight (F k) s * ((Rᵀ*C*U) k i * (Rᵀ*B*U) k i) := by
  rw [Matrix.mul_assoc (thermal A t * _), Matrix.mul_assoc,
    thermal_contract hu ha t hr,thermal_form hr hd]
  have h : Rᵀ * (R * diagonal (fun k => weight (F k) s) * Rᵀ * B) * U =
      diagonal (fun k => weight (F k) s) * (Rᵀ * B * U) := by
    simp only [← Matrix.mul_assoc,hr,one_mul]
  rw [h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [diagonal_mul]
  ring

private theorem split_weight {s β : ℝ} (h : s ∈ Set.Icc (0:ℝ) β) (a b c d : ℝ) :
    2*(weight a (β-s)*weight b s*(c*d)) ≤
      weight a β*(c*c) + weight b β*(c*c) + weight a β*(d*d) + weight b β*(d*d) := by
  have he : weight a (β-s)*weight b s ≤ weight a β + weight b β := by
    unfold weight
    rw [← Real.exp_add]
    rcases le_total a b with hh|hh
    · apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh h.1])
    apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.2)])
  have h' := mul_nonneg (mul_pos (weight_pos a (β-s)) (weight_pos b s)).le (sq_nonneg (c-d))
  linarith only [h',mul_le_mul_of_nonneg_right he (add_nonneg (sq_nonneg c) (sq_nonneg d))]

theorem mixed_le (ha : A.IsSymm) (hd : D.IsSymm)
    {β s r : ℝ} (h : s ∈ Set.Icc (0:ℝ) β) (hr : 0 ≤ r) (hb : Bound B r) (hc : Bound C r)
    (hz : total D β ≤ total A β) :
    (thermal A (β-s) * Cᵀ * thermal D s * B).trace ≤ 2*r^2 * total A β := by
  obtain ⟨U,E,hu,hau⟩ := split_real ha.eq
  obtain ⟨V,F,hv,hdv⟩ := split_real hd.eq
  have ha' (P : SqR ι) (hp : Bound P r) : (thermal A β * (Pᵀ * P)).trace ≤ r^2 * total A β := by
    rw [sq]
    exact symmetric_insertion (hp.transp.mul hp hr hr) (ha.smul _)
  have hd' (P : SqR ι) (hp : Bound P r) :
      ∑ i, ∑ k, weight (F k) β * ((Vᵀ * P * U) k i * (Vᵀ * P * U) k i) ≤ r^2 * total A β := by
    have he := thermal_contract hv hdv β hu Pᵀ Pᵀ
    have ht : Uᵀ * Pᵀ * V = (Vᵀ * P * U)ᵀ := by
      rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [transpose_transpose,ht,sum_comm] at he
    simp only [transpose_apply] at he
    rw [← he,sq]
    exact (symmetric_insertion (hp.mul hp.transp hr hr) (hd.smul _)).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have h₁ := ha' C hc
  have h₂ := ha' B hb
  rw [thermal_contract hu hau β hv] at h₁ h₂
  rw [mixed_form hu hau hv hdv]
  have hx := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun k _ => split_weight h (E i) (F k) ((Vᵀ*C*U) k i) ((Vᵀ*B*U) k i)))
  simp only [← Finset.mul_sum,sum_add_distrib] at hx
  simp only [← Finset.mul_sum] at h₁ h₂
  linarith only [hx,h₁,h₂,hd' C hc,hd' B hb]

end AH.GibbsTrace
