module

public import Pairing.ShadeExp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exponential tails from factorial moments on a restricted ensemble -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Excess
open Heat.Motion

variable {Ω X : Type} {W : Ω → ℝ} {D E : Finset Ω} {a t γ : ℝ}
  {f : X → Ω → ℝ} {p : X → ℝ} {U : Finset X}

def term (W : Ω → ℝ) (D : Finset Ω) (f : X → Ω → ℝ) (U : Finset X) :=
  ∑ ω ∈ D, (∏ i ∈ U, f i ω) * W ω

def factor (γ : ℝ) (f : X → Ω → ℝ) (i : X) (ω : Ω) := gainTest γ (f i ω)

theorem expand (W : Ω → ℝ) (D : Finset Ω) (γ : ℝ) (f : X → Ω → ℝ) (U : Finset X) :
    ∑ ω ∈ D, Real.exp (γ * ∑ i ∈ U, f i ω) * W ω =
      ∑ V ∈ U.powerset, term W D (factor γ f) V := by
  have he (i ω) : Real.exp (γ * f i ω) = 1 + factor γ f i ω := by
    rw [factor,gainTest]
    ring
  simp only [Finset.mul_sum,Real.exp_sum,he,prod_one_add,Finset.sum_mul,term]
  exact sum_comm

theorem moment (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ V ⊆ U, term W D (factor γ f) V ≤ a * ∏ i ∈ V, p i) :
    ∑ ω ∈ D, Real.exp (γ * ∑ i ∈ U, f i ω) * W ω ≤ a * Real.exp (∑ i ∈ U, p i) := by
  rw [expand]
  apply (sum_le_sum fun V hv => h V (mem_powerset.mp hv)).trans
  rw [← Finset.mul_sum,← prod_one_add,Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ _ => add_nonneg zero_le_one (hp _))
    (fun i _ => (add_comm _ _).le.trans (Real.add_one_le_exp (p i)))) ha

theorem large (hw : ∀ ω, 0 ≤ W ω) (he : E ⊆ D) (ha : 0 ≤ a)
    (hγ : 0 ≤ γ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ V ⊆ U, term W D (factor γ f) V ≤ a * ∏ i ∈ V, p i)
    (hf : ∀ ω ∈ E, t ≤ ∑ i ∈ U, f i ω) :
    ∑ ω ∈ E, W ω ≤ a * Real.exp ((∑ i ∈ U, p i) - γ*t) := by
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),mul_comm,Finset.mul_sum]
  apply le_trans _ (moment ha hp h)
  exact (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf ω hω) hγ)) (hw ω)).trans
      (sum_le_sum_of_subset_of_nonneg he fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hw _))

end AH.Census.Group.Excess
