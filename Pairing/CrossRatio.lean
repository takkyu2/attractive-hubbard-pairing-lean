module

public import Pairing.Twin
public import Pairing.Satellite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The mixed log cost of two separated changes, in the original squared determinants -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

namespace Satellite

variable {s s' t t' : Satellite κ} {D : SqR κ} {M : SqR σ}

theorem realization.reg (h : s.realization t D M) : M.det ≠ 0 ↔ (s.pool t D).det ≠ 0 := by
  have he : s.weight ≠ 0 := s.regular
  have hf : t.weight ≠ 0 := t.regular
  have hh := h.squared
  constructor
  · intro hm hu
    rw [hu,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    exact pow_ne_zero _ hm hh
  intro hu hm
  rw [hm,zero_pow (by decide : 2 ≠ 0)] at hh
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero he hf) hu) hh.symm

theorem realization.log (h : s.realization t D M) (hu : (s.pool t D).det ≠ 0) :
    Real.log (M.det^2) =
      2*(Real.log s.weight + Real.log t.weight + Real.log (s.pool t D).det) := by
  have he : s.weight ≠ 0 := s.regular
  have hf : t.weight ≠ 0 := t.regular
  rw [h.squared,log_sq,Real.log_mul (mul_ne_zero he hf) hu,Real.log_mul he hf]

def alter (s s' : Satellite κ) := s.limitLoad - s'.limitLoad

theorem new_pool (he : (s.pool t D).det ≠ 0) :
    (s'.pool t' D).det =
      (s.pool t D).det * (1 + alter s s' * (s.pool t D)⁻¹ + alter t t' * (s.pool t D)⁻¹).det := by
  rw [compare_reduced (s.pool t D) (s'.pool t' D) he,add_assoc,← Matrix.add_mul]
  rw [show s'.pool t' D - s.pool t D = alter s s' + alter t t' by unfold pool alter; abel]

theorem mixed_ratio {a b : ℝ} {l r u v : κ → ℝ}
    {M₀ M₁ M₂ M₃ : SqR σ} {Q : SqR κ}
    (h₀ : s.realization t D M₀) (h₁ : s'.realization t D M₁)
    (h₂ : s.realization t' D M₂) (h₃ : s'.realization t' D M₃)
    (hm : M₀.det ≠ 0) (hq : Controls (s.pool t D)⁻¹ Q)
    (ha : Controls (alter s s') (veil l r a)) (hl : 2*(a*tension l r Q) ≤ 1)
    (hb : Controls (alter t t') (veil u v b)) (hu : 2*(b*tension u v Q) ≤ 1)
    (hs : 8*a*b*tension u r Q*tension l v Q ≤ 1) :
    M₁.det ≠ 0 ∧ M₂.det ≠ 0 ∧ M₃.det ≠ 0 ∧
    |Real.log (M₃.det^2) - Real.log (M₁.det^2) - Real.log (M₂.det^2) + Real.log (M₀.det^2)| ≤
      16*a*b*tension u r Q*tension l v Q := by
  have he := h₀.reg.mp hm
  have hu₁ := (thin_change (ha.mul hq) hl).1.ne_zero
  have hu₂ := (thin_change (hb.mul hq) hu).1.ne_zero
  obtain ⟨hu₃,h⟩ := mixed_change (ha.mul hq) hl (hb.mul hq) hu hs
  have hx := new_pool (s' := s') (t' := t) he
  have hy := new_pool (s' := s) (t' := t') he
  have hz := new_pool (s' := s') (t' := t') he
  have hz₀ (p : Satellite κ) : alter p p = 0 := sub_self _
  rw [hz₀,Matrix.zero_mul,add_zero] at hx
  rw [hz₀,Matrix.zero_mul,add_zero] at hy
  have h₁' := hx.symm ▸ mul_ne_zero he hu₁
  have h₂' := hy.symm ▸ mul_ne_zero he hu₂
  have h₃' := hz.symm ▸ mul_ne_zero he hu₃.ne_zero
  refine ⟨h₁.reg.mpr h₁',h₂.reg.mpr h₂',h₃.reg.mpr h₃',?_⟩
  rw [h₀.log he,h₁.log h₁',h₂.log h₂',h₃.log h₃',hx,hy,hz,Real.log_mul he hu₁,
    Real.log_mul he hu₂,Real.log_mul he hu₃.ne_zero]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩

end Satellite
end AH.Wick.Patch
