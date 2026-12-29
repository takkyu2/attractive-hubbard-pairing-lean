module

public import Pairing.Translation
public import Pairing.Hop
public import Pairing.Reflection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pair occupation, spin densities and the one-site sum rule -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker

namespace AH

variable {X I : Type} [Fintype X]

theorem site_decomposition (x : X) :
    num false x + num true x = mismatch x + (pair x x + pair x x) := by
  rw [mismatch_expand false, Bool.not_false, num_eq,sub_add_cancel]

theorem occ_pair (x : X) : pair x x = occ x ⊗ₖ occ x := by
  rw [pair_tensor,transfer,ft_f]

theorem pair_sq (x : X) : pair x x * pair x x = pair x x := by
  rw [← num_eq,mul_assoc,← mul_assoc (num true x),commute_n true, mul_assoc (num false x),
    n_sq,← mul_assoc,n_sq]

theorem pair_ne_zero (x : X) : pair x x ≠ 0 := by
  intro h
  let z : Bits X := fun _ => true
  have e := congrArg (fun A : Op X => A (z,z) (z,z)) h
  simp [occ_pair,occ,z] at e

theorem pair_empty (x : X) :
    b x * (b x)ᵀ = 1 - (num false x + num true x) + pair x x := by
  rw [b,transpose_mul,mul_assoc,← mul_assoc (c false x),c_ct,
    Matrix.sub_mul,one_mul,Matrix.mul_sub,c_ct,← mul_assoc,
    ← commute_n_c (s := false) (r := true) (x := x) (y := x) (by simp),mul_assoc,
    c_ct,Matrix.mul_sub,mul_one,num_eq]
  abel

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ β : ℝ)

theorem mismatch_nonneg (x : X) : 0 ≤ avg δ t U μ β (mismatch x) := by
  simpa only [mismatch_t,mismatch_sq] using avg_square δ t U μ β (mismatch x)

theorem density_decomposition (x : X) :
    density δ t U μ β = avg δ t U μ β (mismatch x) + 2 * G δ t U μ β x x := by
  rw [local_density δ t U μ β x,site_decomposition,avg_add,avg_add,← two_mul]; rfl

theorem pair_pos (x : X) : 0 < G δ t U μ β x x := by
  have h := avg_square_pos δ t U μ β (pair_ne_zero x)
  rwa [pair_t,pair_sq] at h

theorem density_pos : 0 < density δ t U μ β := by
  rw [density_decomposition δ t U μ β 0]
  exact add_pos_of_nonneg_of_pos (mismatch_nonneg ..) (mul_pos (by norm_num) (pair_pos ..))

theorem G_le (x y : X) : G δ t U μ β x y ≤ density δ t U μ β / 2 := by
  linarith only [density_decomposition δ t U μ β x,density_decomposition δ t U μ β y,
    mismatch_nonneg δ t U μ β x,mismatch_nonneg δ t U μ β y,G_CS δ t U μ β x y]

theorem G_bounds (hU : 0 ≤ U) (hβ : 0 ≤ β) (x y : X) :
    0 ≤ G δ t U μ β x y ∧ G δ t U μ β x y ≤ density δ t U μ β / 2 :=
  ⟨G_nonneg δ t U μ β hU hβ x y,G_le δ t U μ β x y⟩

theorem num_density (s : Bool) (x : X) :
    avg δ t U μ β (num s x) ≤ density δ t U μ β := by
  rw [local_density δ t U μ β x,avg_add]
  cases s
  · exact le_add_of_nonneg_right (avg_square δ t U μ β (c true x))
  · exact le_add_of_nonneg_left (avg_square δ t U μ β (c false x))

theorem density_lt_two : density δ t U μ β < 2 := by
  have h (s : Bool) (x : X) : avg δ t U μ β (num s x) < 1 := by
    have he : (c s x)ᵀ ≠ 0 := by
      intro hz
      have h0 : c s x = 0 := by simpa using congrArg Matrix.transpose hz
      have e := c_car s s x x
      simp [h0] at e
    have ht := avg_square_pos δ t U μ β he
    rw [transpose_transpose,c_ct,avg_sub,avg_one] at ht
    linarith
  rw [local_density δ t U μ β 0,avg_add]
  linarith only [h false 0,h true 0]

end AH
