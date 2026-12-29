module

public import Pairing.CurrentBlocks
import Mathlib.Tactic.Linarith

/-! # An exact subtraction formula for two normalized determinant currents -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

open Patch
variable {M D P E : SqR σ} {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}

variable (h : Chart r v) (j : Chart c w) (h' : Chart r' v) (j' : Chart c' w)

local notation "Y" => outsidePart M P r c r' c' v w

include h j h' j'

theorem split_log
    (hm : M.det ≠ 0) (hp : P.det ≠ 0)
    (ha : (M.submatrix r c).det ≠ 0) (hb : (P.submatrix r' c').det ≠ 0)
    (he : M.submatrix v w = P.submatrix v w)
    (hy : (Y).det ≠ 0) :
    Real.log P.det - Real.log M.det - (Real.log (P.submatrix r' c').det -
      Real.log (M.submatrix r c).det) = Real.log (Y).det := by
  have hf := h'.split j' P
  rw [← he] at hf
  have hs := shielding _ _ _ _ _ _ _ M P _ _ _ _ (h.split j M) hf ha hb hm
  rw [h.outer_eq,j.outer_eq] at hs
  change (P.det / M.det)^2 = ((P.submatrix r' c').det/(M.submatrix r c).det)^2 * (Y).det ^ 2 at hs
  have ht := congrArg Real.log hs
  rw [Real.log_mul (pow_ne_zero _ (div_ne_zero hb ha)) (pow_ne_zero _ hy),
    log_sq,log_sq,log_sq,Real.log_div hp hm,Real.log_div hb ha] at ht
  linarith only [ht]

set_option maxHeartbeats 800000 in
theorem split_current
    (hm : M.det ≠ 0) (hp : P.det ≠ 0)
    (ha : (M.submatrix r c).det ≠ 0) (hb : (P.submatrix r' c').det ≠ 0)
    (he : M.submatrix v w = P.submatrix v w)
    (hd : D.submatrix v w = E.submatrix v w)
    (hy : (Y).det ≠ 0) :
    observe P E - observe M D - (observe (P.submatrix r' c') (E.submatrix r' c') -
      observe (M.submatrix r c) (D.submatrix r c)) =
        observe Y (outsideRate M D P E r c r' c' v w) := by
  have tm := path_speed M D
  have tp := path_speed P E
  have ta := path_part M D r c
  have tb := path_part P E r' c'
  have ty := part_speed D E hm ha hb v w
  have nm : (path M D 0).det ≠ 0 := by simpa using hm
  have np : (path P E 0).det ≠ 0 := by simpa using hp
  have na : ((path M D 0).submatrix r c).det ≠ 0 := by simpa using ha
  have nb : ((path P E 0).submatrix r' c').det ≠ 0 := by simpa using hb
  have ny : (outsidePart (path M D 0) (path P E 0) r c r' c' v w).det ≠ 0 := by simpa using hy
  have hf := ((log_speed tp np).sub (log_speed tm nm)).sub
    ((log_speed tb nb).sub (log_speed ta na))
  have hg := log_speed ty ny
  have hh := hf.unique (hg.congr_of_eventuallyEq (by
    filter_upwards [tm.det.continuousAt.eventually_ne nm,tp.det.continuousAt.eventually_ne np,
      ta.det.continuousAt.eventually_ne na,tb.det.continuousAt.eventually_ne nb,
      ty.det.continuousAt.eventually_ne ny] with s h₁ h₂ h₃ h₄ h₅
    exact split_log h j h' j' h₁ h₂ h₃ h₄
      (by simp only [path,submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,he,hd]) h₅))
  simpa only [path_zero] using! hh

end AH.Wick.Flux
