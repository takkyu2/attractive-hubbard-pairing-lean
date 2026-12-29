module

public import Pairing.Ends
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pass single and mixed prices from finite-strength links to squared determinants -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {C D E F : Ends σ} {M M₁ M₂ M₃ : SqR σ} {x y ε : ℝ}

theorem single (hc : C.valid M) (hd : D.valid M₁)
    (h : ∀ᶠ s in atTop, |(D.amount M₁ s - C.amount M s) - x| ≤ ε) :
    |(Real.log (D.value M₁) - Real.log (C.value M)) - 2*x| ≤ 2*ε := by
  refine le_of_tendsto ((((limit hd).sub (limit hc)).sub_const (2*x)).abs) ?_
  filter_upwards [h] with s hs
  simp only [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem mixed (hc : C.valid M) (hd : D.valid M₁) (he : E.valid M₂) (hf : F.valid M₃)
    (hn : F.count + C.count = D.count + E.count)
    (h : ∀ᶠ s in atTop, |Real.log ((F.put M₃ s).det^2) - Real.log ((D.put M₁ s).det^2) -
        Real.log ((E.put M₂ s).det^2) + Real.log ((C.put M s).det^2)| ≤ ε) :
    |Real.log (F.value M₃) - Real.log (D.value M₁) - Real.log (E.value M₂) +
      Real.log (C.value M)| ≤ ε := by
  refine le_of_tendsto (((((limit hf).sub (limit hd)).sub (limit he)).add (limit hc)).abs) ?_
  filter_upwards [h] with s hs
  simp only [amount_eq]
  have hn' : (F.count:ℝ) + C.count = D.count + E.count := by exact_mod_cast hn
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [hs,congrArg (fun a : ℝ => a * Real.log s) hn']

end Ends
end AH.Wick.Clock
