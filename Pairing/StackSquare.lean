module

public import Pairing.StackCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing centered responses with one common exterior offset -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

omit [Fintype E] [Fintype J] in
theorem energy {X : K → Ω → ℝ} (ho : ∀ k l, k ≠ l → μ (fun o => X k o*X l o) = 0) :
    μ (fun o => (∑ k, X k o)^2) = ∑ k, μ (fun o => (X k o)^2) := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [μ.total (fun k o => ∑ l, X k o * X l o)]
  exact sum_congr rfl fun k _ => by
    rw [μ.total (fun l o => X k o * X l o),sum_eq_single k]
    · exact fun l _ hl => ho k l hl.symm
    simp

omit [Fintype E] [Fintype J] in
theorem accumulate {X : K → Ω → ℝ} {V : Ω → ℝ}
    (ho : ∀ k l, k ≠ l → μ (fun o => X k o*X l o) = 0)
    (hc : ∀ k, μ (fun o => X k o*V o) = 0)
    (hl : ∀ k, B ≤ μ (fun o => (X k o)^2)) :
    Fintype.card K * B ≤ μ (fun o => (V o + ∑ k, X k o)^2) := by
  have he : μ (fun o => (∑ k, X k o) * V o) = 0 := by
    simp only [sum_mul]
    rw [μ.total (fun k o => X k o * V o)]
    exact sum_eq_zero fun k _ => hc k
  have hu : (Fintype.card K:ℝ) * B ≤ μ (fun o => (∑ k, X k o)^2) := by
    rw [energy ho]
    simpa using sum_le_sum (s := univ) (fun k _ => hl k)
  have hv : μ (fun o => (∑ k, X k o)^2 + 2*((∑ k, X k o)*V o)) ≤
      μ (fun o => (V o + ∑ k, X k o)^2) :=
    μ.mono fun o => by nlinarith [sq_nonneg (V o)]
  rw [μ.add,μ.scale,he,mul_zero,add_zero] at hv
  exact hu.trans hv

end AH.Stack
