module

public import Pairing.Reinsert

/-! # Holding the physical row and column labels fixed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {L H : SqR (Grid n X)}
  {R : Pins n X} {A : σ → Placed n X}

namespace ArrayCore

variable [LinearOrder σ] [Fintype σ] (L H A) (M : SqR (Grid n X))

omit [LinearOrder σ] [Fintype σ] in
theorem recode_pulled : pulled L A M =
    (pulled H A M).submatrix (recode L H A) (recode L H A) := by
  ext i j
  simp only [pulled,Matrix.submatrix_apply,recode_origin,recode_position]

theorem recode_det : (pulled L A M).det = (pulled H A M).det := by
  rw [recode_pulled L H,Matrix.det_submatrix_equiv_self]

theorem recode_inv (i j : Labels L A) :
    (pulled L A M)⁻¹ i j = (pulled H A M)⁻¹ (recode L H A i) (recode L H A j) := by
  rw [recode_pulled L H,Matrix.inv_submatrix_equiv]
  rfl

end ArrayCore
end AH.Wick.Clock
