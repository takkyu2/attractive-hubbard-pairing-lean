module

public import Pairing.PricingTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed tolerance and the sixteenth root used for two-point screening -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}

def root (y : ℝ) := Real.exp (Real.log y/16)

def threshold (q : ℝ) (D k : ℕ) := q^(D+k+1)/4

local notation "e₈" => root y

theorem threshold_pos (hq : 0 < q) (D k : ℕ) : 0 < threshold q D k := by
  unfold threshold
  positivity

theorem root_top : Tendsto root atTop atTop := by
  have hl := Real.tendsto_log_atTop.atTop_mul_const (by norm_num : (0:ℝ)<16⁻¹)
  simpa only [root,Function.comp_def,div_eq_mul_inv] using! Real.tendsto_exp_atTop.comp hl

theorem root_eq (hy : 0 < y) : e₈^16 = y := by
  rw [root,← Real.exp_nat_mul]
  norm_num
  rw [show 16*(Real.log y/16) = Real.log y by ring,Real.exp_log hy]

theorem margin (D k : ℕ) (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ y in atTop, 256 ≤ root y ∧ root y^16 = y ∧
      Socket.Margin q (root y) y (threshold q D k) D k := by
  have h₁ := (tendsto_pow_atTop (by decide : 800 ≠ 0)).const_div_atTop (1:ℝ)
  have he : 0 < q^(D+k+1)/2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),root_top.eventually (eventually_ge_atTop 256),
    h₁.eventually (ge_mem_nhds he),(root_top.const_div_atTop 1).eventually (ge_mem_nhds hq)]
    with y hy hb hf hg
  exact ⟨hb,root_eq hy,hq,hq',by linarith only [hb],by unfold threshold; exact le_of_eq (by ring),
    hf,hg⟩

theorem fraction (B N : ℕ) (hx : 0 < ξ) (hx' : ξ ≤ 1) :
    0 < Deck.Layout.budget (Veil.rate B N) (Veil.tighten ξ) ∧
      Deck.Layout.budget (Veil.rate B N) (Veil.tighten ξ) ≤ 1 := by
  have hn : (1:ℝ) ≤ Veil.rate B N := by
    exact_mod_cast (show 1 ≤ Veil.rate B N from Nat.one_le_iff_ne_zero.mpr
      (by unfold Veil.rate; positivity))
  have hp : (0:ℝ) < Veil.rate B N := by linarith
  unfold Deck.Layout.budget Veil.tighten
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  have h₁ : (ξ/2)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  exact h₁.trans (one_le_pow₀ hn)

end AH.Census.Group.Pricing
