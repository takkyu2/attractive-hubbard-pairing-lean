module

public import Pairing.EndsPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniformly bounded four-corner cost forces equality of the total cut counts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {C D E F : Ends σ} {M M₁ M₂ M₃ : SqR σ} {x y ε : ℝ}

theorem log_constant {g : ℝ → ℝ} {u c : ℝ} (hg : Tendsto g atTop (𝓝 u))
    (h : ∀ᶠ s in atTop, |g s + c*Real.log s| ≤ ε) : c = 0 := by
  by_contra hc
  have hp := abs_pos.mpr hc
  have ht := hg.abs.eventually (gt_mem_nhds (show |u| < |u|+1 by linarith))
  have hu := Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop ((ε+|u|+1)/|c|))
  obtain ⟨s,hs,h₁,h₂⟩ := (h.and (ht.and hu)).exists
  have h₃ : |g s| < |u|+1 := h₁
  have h₄ := (div_lt_iff₀ hp).mp (show (ε+|u|+1)/|c| < Real.log s from h₂)
  have h₅ := abs_sub (g s + c*Real.log s) (g s)
  rw [add_sub_cancel_left,abs_mul] at h₅
  exact (not_lt_of_ge (by linarith only [h₅,hs,h₃] : |c| * |Real.log s| ≤ ε + |u| + 1))
    (h₄.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hp.le))

theorem degree (hc : C.valid M) (hd : D.valid M₁) (he : E.valid M₂) (hf : F.valid M₃)
    (h : ∀ᶠ s in atTop, |Real.log ((F.put M₃ s).det^2) - Real.log ((D.put M₁ s).det^2) -
        Real.log ((E.put M₂ s).det^2) + Real.log ((C.put M s).det^2)| ≤ ε) :
    F.count + C.count = D.count + E.count := by
  have hx : 2*((F.count:ℝ) + C.count - (D.count + E.count)) = 0 := by
    refine log_constant (ε := ε) ((((limit hf).sub (limit hd)).sub (limit he)).add (limit hc)) ?_
    filter_upwards [h] with s hs
    simp only [amount_eq]
    convert hs using 2
    ring
  have hy : (F.count:ℝ) + C.count = D.count + E.count := by linarith
  exact_mod_cast hy

end Ends
end AH.Wick.Clock
