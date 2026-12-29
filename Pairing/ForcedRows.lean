module

public import Pairing.GridProbe
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Forcing several pair cuts by overwriting rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace


variable {ι κ : Type} [Fintype ι] [Fintype κ] {u v : κ → ι}

def force (M : SqR ι) (u v : κ → ι) : SqR ι :=
  M + (gather u)ᵀ * (gather v - gather u * M)

theorem force_at (M : SqR ι) (hu : Function.Injective u) (v : κ → ι)
    (i : κ) (j : ι) : force M u v (u i) j = if v i = j then 1 else 0 := by
  rw [force,Matrix.add_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,gather_mul,Matrix.sub_apply]
  simp [gather,hu.eq_iff,ite_mul]

theorem force_out (M : SqR ι) (v : κ → ι) {i : ι} (hi : i ∉ Set.range u) (j : ι) :
    force M u v i j = M i j := by
  rw [force,Matrix.add_apply,Matrix.mul_apply]
  simp [gather,show ∀ k, u k ≠ i from fun k he => hi ⟨k,he⟩]

theorem force_before (M N : SqR ι) (hu : Function.Injective u) (v : κ → ι)
    (h : ∀ i ∉ Set.range u, ∀ j, M i j = N i j) : force M u v = force N u v := by
  ext i j
  by_cases e : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := e
    rw [force_at M hu,force_at N hu]
  rw [force_out M _ e,force_out N _ e,h _ e]

variable [DecidableEq ι] [DecidableEq κ]

theorem force_det {M : SqR ι} (hm : M.det ≠ 0) (hu : Function.Injective u) (v : κ → ι) :
    (force M u v).det = M.det * (M⁻¹.submatrix v u).det := by
  rw [force,det_add_mul _ _ (isUnit_iff_ne_zero.mpr hm),Matrix.sub_mul,
    Matrix.mul_assoc (gather u) M,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),
    Matrix.mul_one,Matrix.sub_mul,projector hu,compression,add_sub_cancel]

end AH.Wick.Clock
