module

public import Pairing.HeatProfile
public import Pairing.CellOverlap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A subprobability centred at any seed site with bounded variation on translated cells -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)

open Cell Swarm

variable {q : ℝ}

def cloud (q : ℝ) (z x : X) : ℝ := Real.exp (-q * mileage g (x-z)) / (4/q)^Fintype.card I

omit [NeZero L] in
theorem cloud_pos (hq : 0 < q) (z x : X) : 0 < cloud g q z x := by
  unfold cloud; positivity

theorem cloud_swap (q : ℝ) (z x : X) : cloud g q z x = cloud g q x z := by
  rw [cloud,cloud,miles_comm]

theorem cloud_total [Fintype X] (hq : 0 < q) (h : q ≤ 1) (z : X) :
    ∑ x, cloud g q z x ≤ 1 := by
  unfold cloud
  rw [← Finset.sum_div,div_le_one (by positivity)]
  let e := g.lay.toEquiv.trans (Equiv.addRight z)
  have he (k : Torus I L) : Real.exp (-q * mileage g (e k - z)) =
      ∏ i, Real.exp (-q * Spectral.dist (k i)) := by
    rw [mileage,Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
    simp [e]
  rw [← Equiv.sum_comp e]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : I => ZMod L)
    (f := fun _ a => Real.exp (-q * Spectral.dist a)),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (dist_series hq h) _

variable {w : ℕ} [NeZero w]

def ratio (I : Type) [Fintype I] (w : ℕ) (q : ℝ) := Real.exp (q*(Fintype.card I*(4*(w:ℝ))))

theorem cover_miles {x y : X} (hw : 4*w ≤ L) (h : Covers g w x y) :
    (mileage g (y-x) : ℝ) ≤ d₀*(4*(w:ℝ)) := by
  have he := (box_mem_iff g hw x y).mp h
  rw [mileage,Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => (4*(w:ℝ))) fun i _ => ?_).trans_eq ?_
  · exact_mod_cast ((min_le_left ..).trans (he i).le :
      Spectral.dist (g.lay.symm (y-x) i) ≤ 4*w)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem cloud_local {x y : X} (hw : 4*w ≤ L) (h : Covers g w x y) (hq : 0 < q)
    (z : X) : cloud g q z y ≤ ratio I w q * cloud g q z x := by
  unfold cloud ratio
  rw [← mul_div_assoc,← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hm := miles_triangle g x y z
  rw [miles_comm g x y] at hm
  have h₁ : (mileage g (x-z) : ℝ) ≤ d₀*(4*(w:ℝ)) + mileage g (y-z) :=
    (by exact_mod_cast hm : (mileage g (x-z) : ℝ) ≤ mileage g (y-x) + (mileage g (y-z):ℝ)).trans
      (add_le_add (cover_miles g hw h) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ hq.le]

end AH.Census.Group.Heat
