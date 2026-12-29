module

public import Pairing.QuotaSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Writing any finite positive mean as masses on its sample space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

variable [Fintype Ω]

def prob (μ : Mean Ω) (o : Ω) := μ (fun x => bit (x = o))

omit [Fintype Ω] [Fintype E] [Fintype J] in
theorem prob_nn (μ : Mean Ω) (o : Ω) : 0 ≤ prob μ o := μ.nonneg fun _ => bit_nn _

omit [Fintype E] [Fintype J] in
theorem integral (μ : Mean Ω) (f : Ω → ℝ) :
    ∑ o, prob μ o * f o = μ f := by
  simp only [prob,← Mean.scale_right]
  rw [← μ.total (fun o x => bit (x=o)*f o)]
  exact μ.congr fun x => by simp [bit]

end AH.Quotas
