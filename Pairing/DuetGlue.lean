module

public import Pairing.DuetFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The gluing identity uses only vanishing of the two cross blocks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι ι' τ τ' κ σ : Type}
  {r c : ι → σ} {r' c' : ι' → σ} {u z : τ → σ} {u' z' : τ' → σ}
  {v w : κ → σ} {M M₁ M₂ M₃ : SqR σ} {χ ψ : σ → ℝ}

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype ι'] [DecidableEq ι'] [Fintype τ'] [DecidableEq τ']
  [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
local notation "e₁" => Chart (Sum.elim r u) v
local notation "e₂" => Chart (Sum.elim c z) w
local notation "N₀" => (M.submatrix v w)

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
theorem Detached.glue (h : Detached M r c u z) (er : e₁) (ec : e₂)
    (h₁ : (M₁.submatrix r c).det ≠ 0) (h₂ : (M₂.submatrix u z).det ≠ 0)
    (hL : localized M M₁ r c) (hR : localized M M₂ u z)
    (H : M₃ = M₁ + M₂ - M) :
    M₃.submatrix er.equiv ec.equiv = (chamber M₁ r c v w h₁).join (chamber M₂ u z v w h₂) N₀ := by
  rw [er.split ec]
  ext ((i|i)|i) ((j|j)|j) <;>
    simp only [H,Satellite.join,Satellite.doubleCore,Satellite.send,Satellite.receive,chamber,
      Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Sum.elim_inl,Sum.elim_inr]
  · rw [hR.1 _ (h.rows.second _),add_sub_cancel_right]
    rfl
  · rw [hR.1 _ (h.rows.second _),hL.2 _ (h.cols.symm.second _),add_sub_cancel_right,h.forward]
    rfl
  · rw [hR.1 _ (h.rows.second _),add_sub_cancel_right]
    rfl
  · rw [hL.1 _ (h.rows.symm.second _),hR.2 _ (h.cols.second _),add_sub_cancel_right,h.reverse]
    rfl
  · rw [hL.1 _ (h.rows.symm.second _),add_sub_cancel_left]
    rfl
  · rw [hL.1 _ (h.rows.symm.second _),add_sub_cancel_left]
    rfl
  · rw [hR.2 _ (h.cols.second _),add_sub_cancel_right]
    rfl
  · rw [hL.2 _ (h.cols.symm.second _),add_sub_cancel_left]
    rfl
  rw [hL.1 _ (er.left_out _),hR.1 _ (er.right_out _),add_sub_cancel_right]

end AH.Wick.Patch
