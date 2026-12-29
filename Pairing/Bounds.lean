module

public import Pairing.CAR
public import Pairing.Pressure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute row and column controls for signed one-particle moves -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
open scoped Kronecker

namespace AH

section Abs
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {A B : Matrix ι ι ℝ} {r s : ℝ}

theorem Bound.transp (h : Bound A r) : Bound Aᵀ r := ⟨h.2, h.1⟩

theorem Bound.add (ha : Bound A r) (hb : Bound B s) : Bound (A + B) (r + s) := by
  constructor <;> intro i
  · refine (sum_le_sum (fun j _ => abs_add_le (A i j) (B i j))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (ha.1 i) (hb.1 i)
  · refine (sum_le_sum (fun j _ => abs_add_le (A j i) (B j i))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (ha.2 i) (hb.2 i)

theorem Bound.smul (h : Bound A r) (hs : 0 ≤ s) : Bound (s • A) (s * r) := by
  constructor <;> intro i <;>
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs, ← Finset.mul_sum]
  · exact mul_le_mul_of_nonneg_left (h.1 i) hs
  · exact mul_le_mul_of_nonneg_left (h.2 i) hs

theorem Bound.sum {α : Type} {d : Finset α} {a : α → Matrix ι ι ℝ} {u : α → ℝ}
    (h : ∀ x ∈ d, Bound (a x) (u x)) : Bound (∑ x ∈ d, a x) (∑ x ∈ d, u x) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp [Bound]
  | @insert x d he ih =>
    rw [sum_insert he, sum_insert he]
    exact (h x (mem_insert_self ..)).add (ih fun y hy => h y (mem_insert_of_mem hy))

theorem abs_rows (ha : Bound A r) (hb : Bound B s) (hs : 0 ≤ s) (i : ι) :
    ∑ j, |(A * B) i j| ≤ r * s := by
  simp only [Matrix.mul_apply]
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
  simp only [abs_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha.1 i) hs)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hb.1 j) (abs_nonneg _)

theorem Bound.mul (ha : Bound A r) (hb : Bound B s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Bound (A * B) (r * s) := by
  refine ⟨abs_rows ha hb hs, fun j => ?_⟩
  have h := abs_rows hb.transp ha.transp hr j
  rw [← transpose_mul, mul_comm s] at h
  exact h

theorem Bound.unit_mul (ha : Bound A 1) (hb : Bound B 1) : Bound (A*B) 1 := by
  simpa using ha.mul hb zero_le_one zero_le_one

theorem Bound.tensor {D : Matrix κ κ ℝ} (h : Bound A 1) (k : Bound D 1) :
    Bound (A ⊗ₖ D) 1 := by
  constructor <;> rintro ⟨i,j⟩ <;>
    simp only [Fintype.sum_prod_type, kronecker_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  · exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) (h.1 i)).trans (k.1 j)
  · exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) (h.2 i)).trans (k.2 j)

theorem unit_bound (ι : Type) [Fintype ι] [DecidableEq ι] : Bound (1 : Matrix ι ι ℝ) 1 := by
  simp [Bound, Matrix.one_apply, apply_ite abs]

end Abs
variable {X : Type} [Fintype X]

theorem f_bound (x : X) : Bound (f x) 1 := by
  constructor
  · intro i
    simp only [f_entry, abs_mul, ← Finset.mul_sum]
    cases i x <;> simp [apply_ite abs]
  · intro i
    change ∑ j, |(f x)ᵀ i j| ≤ 1
    simp only [ft_entry, abs_mul, ← Finset.mul_sum]
    cases i x <;> simp [apply_ite abs]

theorem transfer_bound (x y : X) : Bound (transfer x y) 1 :=
  (f_bound x).transp.unit_mul (f_bound y)

theorem hop_bound (s : Bool) (x y : X) : Bound (hop s x y) 1 := by
  cases s
  · rw [hop_up]; exact (transfer_bound x y).tensor (unit_bound _)
  · rw [hop_down]; exact (unit_bound _).tensor (transfer_bound x y)

theorem pair_bound (x y : X) : Bound (pair x y) 1 := by
  rw [pair_tensor]
  exact (transfer_bound x y).tensor (transfer_bound x y)

end AH
