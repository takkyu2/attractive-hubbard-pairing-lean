module

public import Pairing.Resolve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A real interpolation formula for the finite determinant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unshift {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt (fun s => f (x+s)) d 0) :
    HasDerivAt f d x := by
  let shift := fun u : ℝ => u-x
  have he : HasDerivAt (fun s => f (x+s)) d (shift x) := by simpa [shift] using h
  have hh := he.comp x ((hasDerivAt_id' x).sub_const x)
  simpa [Function.comp_def,shift,add_comm x] using hh

def along (A : SqR ι) (s : ℝ) := 1 + s • A

theorem segment_deriv (D A : SqR ι) (x : ℝ) (hx : (D + x • A).det ≠ 0) :
    HasDerivAt (fun t => Real.log (D + t • A).det) ((D + x • A)⁻¹*A).trace x := by
  have ha : Velocity (fun s => D + (x+s) • A) A := by
    intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add x).mul_const (A i j)).const_add
      (D i j)
  have he := ha.jacobi (by simpa using hx)
  rw [add_zero] at he
  have hh := he.log (by simpa using hx)
  apply unshift
  simpa only [add_zero,mul_div_cancel_left₀ _ hx] using! hh

theorem along_slope (A : SqR ι) (c d : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (along A t).det ≠ 0) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Real.log (1+A).det - c + d/2 =
      ((along A t)⁻¹*A).trace - c + t*d := by
  let f := fun s => Real.log (along A s).det - s*c + s^2*d/2
  let g := fun s => ((along A s)⁻¹*A).trace - c + s*d
  have hf (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g s) s := by
    have hid := hasDerivAt_id' s
    have hd := ((segment_deriv 1 A s (h s hs)).sub (hid.mul_const c)).add
      (((hid.pow 2).mul_const d).div_const 2)
    convert hd using 1
    · rfl
    unfold g along
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Set.Ioo_subset_Icc_self hs))
  refine ⟨t,ht,?_⟩
  simpa [f,g,along] using he.symm

end AH.Wick
