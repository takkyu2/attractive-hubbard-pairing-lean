module

public import Pairing.Smooth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # A test potential with constant values on the two endpoint patches -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block
open Planar

variable {n l : ℕ}

theorem rad_shift (z : Coord n) (k : ℕ) :
    rad (z+(k:Coord n)) ≤ rad z + k ∧ rad z ≤ rad (z+(k:Coord n)) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    have h := rad_step (z+(k:Coord n))
    omega

theorem R_lift (x : Plane n) (i : Plane l) :
    R (x+lift n i) ≤ R x + side l ∧ R x ≤ R (x+lift n i) + side l := by
  have h := rad_shift x.1 i.1.val
  have h' := rad_shift x.2 i.2.val
  have e := i.1.val_lt
  have e' := i.2.val_lt
  simp only [R,lift,Prod.fst_add,Prod.snd_add]
  omega

theorem R_shifts (x : Plane n) (i j : Plane l) :
    R (x+lift n i-lift n j) ≤ R x + 2*side l ∧
    R x ≤ R (x+lift n i-lift n j) + 2*side l := by
  have h := R_lift x i
  have h' := R_lift (x+lift n i-lift n j) j
  rw [sub_add_cancel] at h'
  omega

theorem harmonic_upper (d : ℕ) : harmonicSum d ≤ 2 * Real.log (1+(d:ℝ)) := by
  induction d with
  | zero => simp [harmonicSum]
  | succ d ih =>
    rw [harmonic_succ,Nat.cast_succ]
    have he := Real.log_le_sub_one_of_pos (show 0 < (1+(d:ℝ))/(1+((d:ℝ)+1)) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    have h : (2*(d:ℝ)+1)⁻¹ ≤ 2*(1-(1+(d:ℝ))/(1+((d:ℝ)+1))) := by
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) d]
    linarith only [ih,he,h]

def level (w d : ℕ) (u : ℝ) (r : ℕ) :=
  u*harmonicSum (min d r) - u*harmonicSum (min w r)

def annulus (w d : ℕ) (u : ℝ) (x : Plane n) := level w d u (R x)

variable {w d r s : ℕ} {u ν : ℝ} (h : w ≤ d)
include h

theorem level_inside (u : ℝ) (hr : r ≤ w) : level w d u r = 0 := by
  rw [level,min_eq_right (hr.trans h),min_eq_right hr,sub_self]

theorem level_outside (u : ℝ) (hr : d ≤ r) :
    level w d u r = u*(harmonicSum d - harmonicSum w) := by
  rw [level,min_eq_left hr,min_eq_left (h.trans hr),mul_sub]

theorem level_step (u : ℝ) (r : ℕ) :
    level w d u (r+1) - level w d u r =
      if w ≤ r ∧ r < d then u * (2*(r:ℝ)+1)⁻¹ else 0 := by
  rw [level,level,sub_sub_sub_comm,shell_step,shell_step]
  split_ifs <;> first | omega | ring

theorem level_cap (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 < ν)
    (hw : 1 ≤ ν*w) (h₁ : r ≤ s) (h₂ : s ≤ r+1) :
    |2*(level w d u s - level w d u r)| ≤ ν := by
  rcases h₁.eq_or_lt with e|e
  · simp [e,hv.le]
  rw [show s = r+1 by omega,level_step h]
  split
  · rename_i he
    rw [abs_of_nonneg (by positivity),← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hx : (w:ℝ) ≤ r := by exact_mod_cast he.1
    linarith only [hv,hw,hu',mul_le_mul_of_nonneg_left hx hv.le]
  simp [hv.le]

theorem level_sq (u : ℝ) (h₁ : r ≤ s) (h₂ : s ≤ r+1) :
    (level w d u s - level w d u r)^2 ≤
      (u*harmonicSum (min d s) - u*harmonicSum (min d r))^2 := by
  rcases h₁.eq_or_lt with e|e
  · simp [e]
  rw [show s = r+1 by omega,level_step h,shell_step]
  split
  · rename_i he; rw [ite_eq_left he.2]
  · rw [zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _

theorem annulus_energy (n : ℕ) (u : ℝ) :
    Dirichlet (square n) (annulus w d u) ≤ 8*u^2*harmonicSum d := by
  apply le_trans _ (shell_energy n d u)
  refine sum_le_sum fun a _ => ?_
  change (level w d u (R (Planar.dst a)) - level w d u (R (Planar.src a)))^2 ≤
    (u*harmonicSum (min d (R (Planar.dst a))) - u*harmonicSum (min d (R (Planar.src a))))^2
  rcases le_total (R (Planar.src a)) (R (Planar.dst a)) with e|e
  · exact level_sq h u e (R_arc a)
  rw [sub_sq_comm,sub_sq_comm (u*_)]
  exact level_sq h u e (by simpa using R_arc (Planar.rev a))

theorem annulus_small (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 < ν) (hw : 1 ≤ ν*w)
    (x : Plane n) (a : Planar.Arc n) :
    |grad (square n) ((fun z => annulus w d u (z-x)) + (fun z => annulus w d u (z-x))) a| ≤ ν := by
  let v := fun z => annulus w d u (z-x)
  have he : grad (square n) (v+v) a = 2*grad (square n) v a := by
    simp only [grad,Pi.add_apply]; ring
  rw [he]
  unfold v
  rw [grad_origin]
  generalize moveOrigin x a = b
  change |2*(level w d u (R (Planar.dst b)) - level w d u (R (Planar.src b)))| ≤ ν
  rcases le_total (R (Planar.src b)) (R (Planar.dst b)) with e|e
  · exact level_cap h hu hu' hv hw e (R_arc b)
  rw [← neg_sub, mul_neg, abs_neg]
  exact level_cap h hu hu' hv hw e (by simpa using R_arc (Planar.rev b))

omit h in
theorem endpoints (x y : Plane n) (u : ℝ) (hs : 2*side l ≤ d)
    (hr : d + 2*side l ≤ R (y-x)) (i : Plane l) :
    let v := smooth (lift n (l := l)) (fun z => annulus (2*side l) d u (z-x))
    2*(v (x+lift n i)-v (y+lift n i)) = -2*u*(harmonicSum d - harmonicSum (2*side l)) := by
  have hx (j : Plane l) : annulus (2*side l) d u (x+lift n i-lift n j-x) = 0 := by
    rw [annulus,show x+lift n i-lift n j-x = (0:Plane n)+lift n i-lift n j by abel]
    apply level_inside hs
    simpa only [R_zero,zero_add] using (R_shifts (0:Plane n) i j).1
  have hy (j : Plane l) : annulus (2*side l) d u (y+lift n i-lift n j-x) =
      u*(harmonicSum d-harmonicSum (2*side l)) := by
    rw [annulus,show y+lift n i-lift n j-x = (y-x)+lift n i-lift n j by abel]
    apply level_outside hs
    have e := (R_shifts (y-x) i j).2
    omega
  dsimp only
  rw [smooth_plateau _ _ _ _ hx,smooth_plateau _ _ _ _ hy]
  ring

end AH.Block
