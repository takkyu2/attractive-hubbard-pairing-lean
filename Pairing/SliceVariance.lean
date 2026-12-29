module

public import Pairing.SliceProject
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An additive cost for comparing the physical score one plane at a time -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

omit [Fintype E] [Fintype J]
variable [Fintype Ω]

omit [Fintype K] in
theorem perturb {X R G : Ω → ℝ} (hg : μ (fun o => X o * G o) = 0)
    (hb : ∀ o, prob μ o ≠ 0 → |R o - G o| ≤ B) :
    μ (fun o => (X o)^2)/2 - 2*B^2 ≤ μ (fun o => (X o)^2) + 2*μ (fun o => X o * R o) := by
  have he : μ (fun o => 2*(X o * G o)) ≤
      μ (fun o => (1/2:ℝ)*(X o)^2 + 2*(X o * R o) + 2*B^2) := by
    rw [← integral,← integral]
    refine sum_le_sum fun o _ => ?_
    by_cases h : prob μ o = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (prob_nn _ _)
    have hh := sq_le_sq.mpr ((hb o h).trans (le_abs_self _))
    nlinarith only [hh,sq_nonneg (X o+2*(R o-G o))]
  rw [μ.scale,hg,μ.add,μ.add,μ.scale,μ.scale,μ.const] at he
  linarith only [he]

theorem independent_errors {X G : K → Ω → ℝ} {R : Ω → ℝ}
    (ho : ∀ k l, k ≠ l → μ (fun o => X k o * X l o) = 0)
    (hg : ∀ k, μ (fun o => X k o * G k o) = 0)
    (hb : ∀ k o, prob μ o ≠ 0 → |R o - G k o| ≤ B)
    (hl : ∀ k, H ≤ μ (fun o => (X k o)^2)) :
    (Fintype.card K:ℝ) * (H/2 - 2*B^2) ≤ μ (fun o => (R o + ∑ k, X k o)^2) := by
  have he : ∀ k, H/2 - 2*B^2 ≤ μ (fun o => (X k o)^2) + 2*μ (fun o => X k o * R o) :=
    fun k => le_trans (sub_le_sub (div_le_div_of_nonneg_right (hl k) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) (perturb (hg k) (hb k))
  have hh := sum_le_sum (s := univ) (fun k _ => he k)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,← energy ho,
    ← μ.total (fun k o => X k o * R o),← μ.scale,← μ.add] at hh
  refine hh.trans (μ.mono fun o => ?_)
  rw [← sum_mul]
  nlinarith only [sq_nonneg (R o)]

end AH.Stack
