module

public import Pairing.BankReserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # A size-independent solution of the scalar inequality -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

variable {t β A B C H E F : ℝ}

local notation "D₀" => (4*Y^163)
local notation "E₀" => boosted t β Y m
local notation "B₀" => crossing t β m
local notation "a₀" => (1/Y^1500)
local notation "A₀" => bankPrice a₀ (defectLimit t β m) 393216

theorem bank_budget (hy : 1024 ≤ Y) (ha : 0 ≤ A) (hu : A ≤ 1/Y^1300)
    (hb : 0 ≤ B) (hb' : B ≤ Y^410) (hf : 1024 ≤ F) (hf' : 8*F + F ≤ Y^410)
    (hh : D₀*(B*B) ≤ F/2) (hc : 1 ≤ C) (hc' : C ≤ Y^2) :
    feedback A B C (8*F) < 1 ∧ reaction A B C D₀ (8*F) (8*F+F) ≤ F ∧
      A*(8*F)*(8*F+F)*C*768 ≤ F ∧ 2*(A*(8*F)*C^2) ≤ 1 := by
  have hp : 1 ≤ Y := by linarith
  have hm : 0 ≤ F := by linarith
  have hv : 0 ≤ C := by linarith
  have ho : 1 ≤ Y^410 := one_le_pow₀ hp
  have h (u v : ℝ) (h₁ : 0 ≤ u) (h₂ : u ≤ Y^410) (h₃ : 0 ≤ v) (h₄ : v ≤ Y^410) :
      A*(u*v*C) ≤ 1/1024 ∧ A*(u*C*v*C) ≤ 1/1024 := by
    have hs := bank_reserve hy ha hu h₁ h₂ h₃ h₄ hv hc'
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₁ hc) h₃) hv) ha) hs,hs⟩
  have h₁ := h B 1 hb hb' zero_le_one ho
  have h₂ := h (8*F) 1 (by positivity) (by linarith) zero_le_one ho
  have h₃ := h (8*F) B (by positivity) (by linarith) hb hb'
  have h₄ := h B (8*F+F) hb hb' (by positivity) hf'
  have h₅ := h (8*F) (8*F+F) (by positivity) (by linarith) (by positivity) hf'
  unfold feedback reaction
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h₁.1,h₂.2]
  · linarith only [hh,h₃.1,h₄.1,h₅.2,hf]
  · linarith only [h₅.1,hf]
  linarith only [h₂.2]

theorem bank_operating (hy : 1024 ≤ Y) (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ Y^101) :
    feedback A₀ B₀ 393216 (8*E₀) < 1 ∧
    reaction A₀ B₀ 393216 D₀ (8*E₀) (8*E₀+E₀) ≤ E₀ ∧
    A₀*(8*E₀)*(8*E₀+E₀)*393216*768 ≤ E₀ ∧ 2*(A₀*(8*E₀)*393216^2) ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := bank_charge hy hl hc
  obtain ⟨_,h₂,h₃⟩ := boost_hi hy hl hc
  obtain ⟨h₄,h₅⟩ := boost_lo (t := t) (β := β) (m := m) hy
  exact bank_budget hy h₀ h₁ (by unfold crossing; positivity) h₂ h₄ h₃ h₅
    (by norm_num) (by nlinarith only [hy])

end AH.Sweep.Beacon
