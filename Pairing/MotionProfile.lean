module

public import Pairing.MotionBias
public import Pairing.HeatMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform heat-kernel tail around the rounded drift, on a periodic lattice -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

def deviationCost (p : I → ℝ) (T : ℝ) (v : I → ℤ) :=
  ∑ i, |(v i:ℝ) - 2*T*p i|

theorem miles_project (a b : I → ℤ) :
    (mileage g (project g a - project g b):ℝ) ≤ ∑ i, |(a i:ℝ)-(b i:ℝ)| := by
  simp only [mileage,project,map_sub,g.lay.symm_apply_apply,Pi.sub_apply,← Int.cast_sub,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have he := int_dist (L := L) (a i-b i)
  rw [← Int.cast_abs]
  have hh : (Spectral.dist ((a i-b i:ℤ):ZMod L) : ℤ) ≤ |a i-b i| := by
    rcases le_total 0 (a i-b i) with h|h
    · rw [abs_of_nonneg h]; omega
    rw [abs_of_nonpos h]; omega
  exact_mod_cast hh

theorem wobble_cost (u : B → ℝ) (p : I → ℝ) (v : I → ℤ) (w : Word B I) :
    (mileage g (dest δ w - project g v):ℝ) ≤ wobble p u w + deviationCost p (∑ b, u b) v := by
  have he : dest δ w = project g (rise w) := by
    apply g.lay.symm.injective
    rw [project,g.lay.symm_apply_apply]
    exact funext (project_rise g w)
  rw [he,wobble,deviationCost,← sum_add_distrib]
  apply (miles_project g _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_sub_comm (v i:ℝ)]
  exact abs_sub_le _ _ _

theorem boost_distance (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (y : X) (v : I → ℤ) :
    massAt δ (drift p) u y * Real.exp (q*((mileage g (y - project g v):ℝ) - deviationCost p Θ v)) ≤
      Real.exp (Θ*(2*d₀*q^2)) * ∑ a : I → Bool, massAt δ (boost (drift p) (AH.offset (wind q a))) u y := by
  unfold massAt
  rw [Finset.sum_mul,sum_comm (s := (univ : Finset (I → Bool))), Finset.mul_sum]
  apply sum_le_sum
  intro w _
  by_cases h : dest δ w = y
  · subst y
    simp only [ite_true]
    apply le_trans _ (word_boost hp hq hq' hu w)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (wobble_cost g u p v w)) hq)) (law_nn (drift_nn hp) hu _)
  simp [h]

end AH.Census.Group.Heat.Motion
