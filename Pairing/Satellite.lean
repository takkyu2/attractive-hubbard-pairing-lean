module

public import Pairing.Interface
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Eliminate two interiors with independent numbering and no direct coupling -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

structure Satellite (κ : Type) where
  idx : Type
  [finite : Fintype idx]
  [dec : DecidableEq idx]
  core : SqR idx
  outgoing : Matrix idx κ ℝ
  incoming : Matrix κ idx ℝ
  regular : core.det ≠ 0

attribute [instance] Satellite.finite Satellite.dec

namespace Satellite

variable (s t : Satellite κ)

def weight := s.core.det
def limitLoad := load s.core s.outgoing s.incoming
def pool (D : SqR κ) := D - s.limitLoad - t.limitLoad

def doubleCore := fromBlocks s.core 0 0 t.core
def send := Matrix.of (Sum.elim s.outgoing t.outgoing)
def receive : Matrix κ (s.idx ⊕ t.idx) ℝ :=
  Matrix.of fun i => Sum.elim (s.incoming i) (t.incoming i)
def join (D : SqR κ) := fromBlocks (doubleCore s t) (send s t) (receive s t) D

omit [Fintype κ] [DecidableEq κ] in
theorem core_inv : (doubleCore s t)⁻¹ = fromBlocks s.core⁻¹ 0 0 t.core⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp only [doubleCore,fromBlocks_multiply,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr s.regular),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr t.regular),
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,fromBlocks_one]

omit [Fintype κ] [DecidableEq κ] in
theorem combine : load (doubleCore s t) (send s t) (receive s t) =
    s.limitLoad + t.limitLoad := by
  rw [load,core_inv]
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,send,receive,Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add,add_zero,Matrix.add_apply,
    limitLoad,load]
  rfl

theorem joint_det (D : SqR κ) :
    (join s t D).det = s.weight*t.weight*(pool s t D).det := by
  have he : (doubleCore s t).det = s.weight*t.weight := Matrix.det_fromBlocks_zero₂₁ ..
  rw [join,split_det _ _ _ _ (by rw [he]; exact mul_ne_zero s.regular t.regular),he,
    reduced,combine,← sub_sub,pool]

def realization (D : SqR κ) (M : SqR σ) :=
  ∃ r c : ((s.idx ⊕ t.idx) ⊕ κ) ≃ σ, M.submatrix r c = s.join t D

variable {s t} {M : SqR σ} {D : SqR κ}

theorem realization.squared (h : s.realization t D M) :
    M.det^2 = (s.weight*t.weight*(pool s t D).det)^2 := by
  obtain ⟨r,c,h⟩ := h
  rw [← sq_perm M r c,h,joint_det]

theorem realization.inverse (h : s.realization t D M) (hm : M.det ≠ 0) :
    ∃ r c : ((s.idx ⊕ t.idx) ⊕ κ) ≃ σ, M.submatrix r c = s.join t D ∧
      M⁻¹.submatrix (c ∘ Sum.inr) (r ∘ Sum.inr) = (pool s t D)⁻¹ := by
  obtain ⟨r,c,h⟩ := h
  have he : (doubleCore s t).det = s.weight*t.weight := Matrix.det_fromBlocks_zero₂₁ ..
  refine ⟨r,c,h,?_⟩
  rw [change_exterior (doubleCore s t) (send s t) (receive s t) D M r c h
    (by rw [he]; exact mul_ne_zero s.regular t.regular) hm,reduced,combine,← sub_sub,pool]

end Satellite
end AH.Wick.Patch
