module

public import Pairing.Legible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Making the total regional clock cost small before taking the mesh limit -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group

def lowerTime (D y : ℝ) := D*y^200/4

def capCost (M K : ℕ) (E D η r y : ℝ) :=
  (M:ℝ)*(E*y^200*Real.exp (-y) + K*(2/y)) + r*(M*(M*(384/(lowerTime D y*η^2))))

structure Tuning (M K : ℕ) (E D η r y : ℝ) : Prop where
  large : 1 ≤ y
  guard : 60*r^3 ≤ y^199
  margin : 2 ≤ lowerTime D y
  good : r^2*capCost M K E D η r y ≤ 1

variable {M K : ℕ} {E D η r y : ℝ}

theorem tune (M K : ℕ) (E r : ℝ) (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ y in atTop, Tuning M K E D η r y := by
  have ht : Tendsto (lowerTime D) atTop atTop := by
    change Tendsto (fun y => D*y^200/4) atTop atTop
    simp only [div_eq_mul_inv]
    exact ((tendsto_pow_atTop (by norm_num : (200:ℕ) ≠ 0)).const_mul_atTop hD).atTop_mul_const
      (by norm_num)
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 200).const_mul E
  have h₂ : Tendsto (fun y : ℝ => 2/y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ : Tendsto (fun y => 384/(lowerTime D y*η^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.atTop_mul_const (by positivity))
  have ht' : Tendsto (fun y => r^2*capCost M K E D η r y) atTop (𝓝 0) := by
    have hh := (((h₁.add (h₂.const_mul (K:ℝ))).const_mul (M:ℝ)).add
      (((h₃.const_mul (M:ℝ)).const_mul (M:ℝ)).const_mul r)).const_mul (r^2)
    simpa only [capCost,mul_assoc,mul_zero,add_zero] using hh
  have hg : Tendsto (fun y : ℝ => y^199) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop (60*r^3)),
    ht.eventually (eventually_ge_atTop 2),ht'.eventually (ge_mem_nhds zero_lt_one)]
    with y h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Tuning.bound (h : Tuning M K E D η r y) {x : ℝ} {H B : ℕ} {q : ℝ}
    (hq : q ≤ E*y^200*Real.exp (-y)) (hh : H*x ≤ 2/y) (hb : (B:ℝ) ≤ r) :
    r^2*clockToll M K H B q x (lowerTime D y) η ≤ 1 := by
  refine le_trans ?_ h.good
  have hp := zero_lt_one.trans_le h.large
  have hd : 0 < lowerTime D y := by linarith [h.margin]
  unfold clockToll capCost
  rw [mul_assoc (K:ℝ) (H:ℝ) x]
  gcongr

end AH.Census.Group
