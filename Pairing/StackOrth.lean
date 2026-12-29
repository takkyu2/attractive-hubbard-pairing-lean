module

public import Pairing.StackCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orthogonality of centered slice observables in the observed distribution -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

variable {P : Book (lift K u) (lift K v) p J} {j : J}

omit [Fintype J] in
theorem cancel (P : Book (lift K u) (lift K v) p J) (j : J) (hl : k ≠ l)
    (f g : (E → ℤ) → ℝ) :
    P.part none j (fun t => noise P j k f (plane k t)*g (plane l t)) = 0 := by
  have hh := factor P j (fun i t => (if i = k then noise P j k f t else 1) *
    (if i = l then g t else 1))
  simp only [prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at hh
  rw [hh]
  apply prod_eq_zero (mem_univ k)
  simpa [hl] using noise_zero P j k f

theorem mean_cancel (h : P.Observed μ idx curr Z) (hz : 0 < Z)
    (k : K) (f : (E → ℤ) → ℝ) (v₀ : J → ℝ) :
    μ (fun o => noise P (idx o) k f (plane k (curr o)) * v₀ (idx o)) = 0 := by
  apply mul_left_cancel₀ hz.ne'
  rw [mul_zero,h (fun j t => noise P j k f (plane k t)*v₀ j)]
  refine sum_eq_zero fun j _ => ?_
  have he : P.part none j (fun t => noise P j k f (plane k t)*v₀ j) =
      P.part none j (fun t => noise P j k f (plane k t))*v₀ j := by
    simp only [Book.part,mul_assoc,sum_mul]
  rw [he,noise_part,zero_mul,mul_zero]

theorem orth (h : P.Observed μ idx curr Z) (hz : 0 < Z)
    (hl : k ≠ l) (f g : (E → ℤ) → ℝ) :
    μ (fun o => noise P (idx o) k f (plane k (curr o)) *
      noise P (idx o) l g (plane l (curr o))) = 0 := by
  apply mul_left_cancel₀ hz.ne'
  rw [mul_zero,h (fun j t => noise P j k f (plane k t)*noise P j l g (plane l t))]
  exact sum_eq_zero fun j _ => by rw [cancel P j hl,mul_zero]

end AH.Stack
