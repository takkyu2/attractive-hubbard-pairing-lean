module

public import Pairing.ChargedTapes
public import Pairing.CutTime
public import Pairing.ArcLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over the ordinary marked step and cut an even mesh in two. -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wire.Many
open GibbsTrace Records

variable {X I : Type} [Fintype X] {n : ℕ}

theorem marginals (F : Coord n → Mark X → Op X) :
    (cycleProd (fun k => ∑ a, F k a)).trace =
      ∑ T : Tape n X, (cycleProd (fun k => F k (T k))).trace := by
  simp only [cycle_trace,Matrix.sum_apply]
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ β : ℝ)

def sweep (u : ℝ) := ∑ i, ordinary δ t U μ β u i

theorem sweep_deriv :
    HasDerivAt (sweep δ t U μ β) ((-β) • H δ t U μ) 0 := by
  let D := oneColor δ t (μ+U/2) β
  let K := D ⊗ₖ 1 + 1 ⊗ₖ D
  let T := ∑ p : X × Bool, Records.pin p ⊗ₖ Records.pin p
  let a := β*U/2 * Fintype.card X
  let r := β*U/2
  have hf (u : ℝ) : sweep δ t U μ β u =
      (1-u*a) • ((1 : Op X)+u • K) + (u*r) • T := by
    simp only [sweep,Fintype.sum_option,ordinary,← Finset.smul_sum,factor0,bare_step,K,T,D,a,r]
  have hi := hasDerivAt_id' (0:ℝ)
  have h : HasDerivAt (fun u : ℝ => u • K) K 0 := by simpa using! hi.smul_const K
  have hd := (((hi.mul_const a).const_sub 1).fun_smul
    (h.const_add (1 : Op X))).fun_add ((hi.mul_const r).smul_const T)
  simp only [zero_smul,zero_mul,add_zero,sub_zero,one_mul,one_smul] at hd
  rw [← pin_generator,generator,funext hf]
  change HasDerivAt _ (K+r • T-a • (1 : Op X)) _
  convert hd using 1 <;> try rfl
  rw [neg_smul]
  abel

def middle {m : ℕ} (e : side n = 2*m) := zIndex n ⟨m,by unfold side at e ⊢; omega⟩

theorem middle_ne {m : ℕ} (e : side n = 2*m) : middle e ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [middle,zIndex_val,ZMod.val_zero] at this
  change m = 0 at this
  have hp : 0 < side n := by unfold side; omega
  omega

theorem cut_total {m : ℕ} (e : side n = 2*(m+1)) (A B : Op X) (u : ℝ) :
    |(A * sweep δ t U μ β u ^ m * (B * sweep δ t U μ β u ^ m)).trace| ≤
      total {0,middle e} (fun k => if k = 0 then A else B) (ordinary δ t U μ β u) := by
  let F := place {0,middle e} (fun k => if k = 0 then A else B) (ordinary δ t U μ β u)
  have he : cycleProd (fun k => ∑ a, F k a) = A * sweep δ t U μ β u ^ m *
      (B * sweep δ t U μ β u ^ m) := by
    apply split_cycle (by omega)
    intro i
    have hz : zIndex n i = 0 ↔ i.val = 0 := by
      constructor
      · intro h; rw [← zIndex_val,h,ZMod.val_zero]
      intro h; change (i.val : Coord n) = 0
      rw [h,Nat.cast_zero]
    have hm : zIndex n i = middle e ↔ i.val = m+1 := by
      rw [middle,(zIndex n).injective.eq_iff,Fin.ext_iff]
    simp only [Function.comp_apply,F,place,mem_insert,mem_singleton,hz,hm]
    by_cases h : i.val = 0
    · simp [h]
    by_cases hh : i.val = m+1
    · simp [hh]
    simp [h,hh,sweep]
  rw [← he,marginals]
  exact abs_sum_le_sum_abs ..

end AH.Wire.Many
