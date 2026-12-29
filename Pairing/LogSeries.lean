module

public import Pairing.LogPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # First and second order bounds in terms of closed paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Resolves
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B W : SqR ι}

theorem line (h : Resolves B W) (ha : Controls A B) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (along A t).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (h.unit (ha.scale (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact ht.2)))

theorem log (h : Resolves B W) (ha : Controls A B) :
    |Real.log (1+A).det| ≤ (W*B).trace := by
  obtain ⟨t,ht,he⟩ := along_slope A 0 0 (h.line ha)
  have hs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  simp only [sub_zero,zero_div,add_zero,mul_zero] at he
  rw [he]
  exact ((h.inverse (ha.scale hs)).mul ha).tr

theorem linear (h : Resolves B W) (ha : Controls A B) :
    |Real.log (1+A).det - A.trace| ≤ (W*B*B).trace := by
  obtain ⟨t,ht,he⟩ := along_slope A A.trace 0 (h.line ha)
  have hs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  simp only [zero_div,add_zero,mul_zero] at he
  have hu := ((h.update (ha.scale hs)).mul ha).tr
  rw [Matrix.sub_mul,one_mul,trace_sub] at hu
  rw [he]
  exact hu

theorem quadratic (h : Resolves B W) (ha : Controls A B) :
    |Real.log (1+A).det - A.trace + (A*A).trace/2| ≤ (W*B*B*B).trace := by
  obtain ⟨t,ht,he⟩ := along_slope A A.trace (A*A).trace (h.line ha)
  have hs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  let R := (1 + t • A)⁻¹
  have hr : R + t • (R * A) = 1 := by
    simpa only [R,Matrix.mul_add,mul_one,Matrix.mul_smul] using
      Matrix.nonsing_inv_mul (1 + t • A) (h.unit (ha.scale hs))
  have hw : R*A - A + t • (A*A) = -(t • ((R - 1)*A*A)) := by
    have hx := congrArg (fun M : SqR ι => M * A) hr
    rw [Matrix.add_mul,Matrix.smul_mul,one_mul] at hx
    rw [Matrix.sub_mul,one_mul,Matrix.sub_mul,smul_sub]
    conv_lhs => rw [eq_sub_of_add_eq hx]
    abel
  rw [he]
  have hu := ((((h.update (ha.scale hs)).mul ha).mul ha).scale hs).neg.tr
  unfold R at hw
  rw [← hw,trace_add,trace_sub,trace_smul,smul_eq_mul] at hu
  exact hu

end AH.Wick.Resolves
