module

public import Pairing.Screened
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cutoff comparing two unrelated internal numberings -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
  (A' : SqR τ) (B' : Matrix τ κ ℝ) (C' : Matrix κ τ ℝ)
  (R S : Matrix ι τ ℝ)

def flux := R * A' - A * S

theorem cross_identity (ha : A.det ≠ 0) (ha' : A'.det ≠ 0)
    (hb : R * B' = B) (hc : C * S = C') :
    load A B C - load A' B' C' = C * (A⁻¹ * flux A A' R S * A'⁻¹) * B' := by
  rw [flux,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc _ A,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_mul,
    Matrix.mul_assoc _ _ A'⁻¹,Matrix.mul_assoc R A',Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ha'),Matrix.mul_one,Matrix.mul_sub,← Matrix.mul_assoc C S,hc,
    Matrix.sub_mul,load,load,← hb]
  simp only [Matrix.mul_assoc]

def volume (W : Matrix ι τ ℝ) := ∑ i, ∑ j, |W i j|
def leftSize (i : κ) := ∑ x, |C i x|
def rightSize (j : κ) := ∑ y, |B' y j|

omit [DecidableEq ι] [DecidableEq τ] in
theorem between (G : SqR ι) (H : SqR τ) (W : Matrix ι τ ℝ) (x : ι) (y : τ)
    {m : ℝ}
    (hd : ∀ i j, W i j ≠ 0 → |G x i| * |H j y| ≤ m) :
    |(G * W * H) x y| ≤ m * volume W := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,volume,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  by_cases he : W i j = 0
  · simp [he]
  rw [abs_mul,abs_mul,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hd i j he) (abs_nonneg _)

omit [DecidableEq ι] [DecidableEq τ] in
theorem around (D : Matrix ι τ ℝ) {m : ℝ}
    (i j : κ) (hd : ∀ x y, C i x ≠ 0 → B' y j ≠ 0 → |D x y| ≤ m) :
    |(C * D * B') i j| ≤ m * leftSize C i * rightSize B' j := by
  rw [Matrix.mul_apply,rightSize,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  by_cases hy : B' y j = 0
  · simp [hy]
  rw [abs_mul,Matrix.mul_apply,leftSize,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x _ => ?_)) (abs_nonneg _)
  by_cases hx : C i x = 0
  · simp [hx]
  rw [abs_mul,mul_comm m]
  exact mul_le_mul_of_nonneg_left (hd x y hx hy) (abs_nonneg _)

def veil (l r : κ → ℝ) (b : ℝ) : SqR κ := Matrix.of fun i j => b * l i * r j

theorem flux_bound (ha : A.det ≠ 0) (ha' : A'.det ≠ 0)
    (hb : R * B' = B) (hc : C * S = C')
    {m : ℝ}
    (hd : ∀ i j x y u v, C i x ≠ 0 → B' y j ≠ 0 → flux A A' R S u v ≠ 0 →
      |A⁻¹ x u| * |A'⁻¹ v y| ≤ m) :
    Controls (load A B C - load A' B' C')
      (veil (leftSize C) (rightSize B') (m * volume (flux A A' R S))) := by
  rw [cross_identity _ _ _ _ _ _ _ _ ha ha' hb hc]
  intro i j
  exact around C B' _ (m := m * volume (flux A A' R S)) i j fun x y hx hy =>
    between _ _ _ _ _ fun u v => hd i j x y u v hx hy

end AH.Wick.Patch
