module

public import Pairing.GridMatrix
import Mathlib.Tactic.Ring

/-! # The sparse support, including the two possible pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} [Fintype X]
  (x y : Fin (n+1) → X) (a b : Fin (n+1) → ℝ)

omit [Fintype X] in
theorem injectRows {ι : Type} (A : Matrix (Fin (n+1)) ι ℝ)
    (i : Fin (n+1)) (z : X) (j : ι) :
    ((pick y)ᵀ * A) (i,z) j = if y i = z then A i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,pick,gather,Matrix.of_apply,atSite,Prod.mk.injEq,ite_and]
  simp

omit [Fintype X] in
theorem free_entry (i j : Fin (n+1)) (z w : X) :
    free n X (i,z) (j,w) = if z = w then diff n i j else 0 := by
  simp [free,Matrix.one_apply]

theorem changed (i : Fin (n+1)) (j : Grid n X) :
    changeRows x y a b i j =
      (a i-1) * free n X (i,y i) j + b i * (if (i,x i) = j then 1 else 0) := by
  rw [changeRows,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.add_apply,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.diagonal_mul,pick,gather_mul]
  rw [pick,gather,Matrix.of_apply,atSite,atSite,sub_mul,one_mul]
  split_ifs <;> rfl

theorem row (i : Fin (n+1)) (z : X) (j : Grid n X) :
    system x y a b (i,z) j = if y i = z then
      a i * free n X (i,z) j + b i * (if (i,x i) = j then 1 else 0)
    else free n X (i,z) j := by
  rw [system,Matrix.add_apply,injectRows,changed]
  split
  · subst z
    ring
  simp

theorem full_pin (i : Fin (n+1)) (hx : x i = y i)
    (ha : a i = 0) (hb : b i = 1) (j : Grid n X) :
    system x y a b (i,y i) j = if (i,y i) = j then 1 else 0 := by
  simp [row,hx,ha,hb]

theorem void_pin (i : Fin (n+1)) (hx : x i = y i)
    (ha : a i = 1) (hb : b i = -1) (j : Fin (n+1)) (w : X) :
    system x y a b (i,y i) (j,w) =
      if y i = w then turn n i j - step n i j else 0 := by
  by_cases h : y i = w
  · simp [row,hx,ha,hb,free_entry,diff,h,Matrix.one_apply]
    split <;> ring
  simp [row,hx,ha,hb,free_entry,h]

end AH.Wick.Clock
