module

public import Pairing.Local
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Implementing mode permutations

A swap on the occupation basis without a sign would give incorrect
translations of the electron trace. We construct the implementer using
the actual CAR, including the case where a mode crosses the boundary.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset

namespace AH

variable {X : Type} [Fintype X]

abbrev Mode (X : Type) := X × Bool
def a (i : Mode X) := c i.2 i.1

theorem a_car (i j : Mode X) :
    a i * (a j)ᵀ + (a j)ᵀ * a i = if i = j then 1 else 0 := by
  simp only [a,c_car,Prod.ext_iff,and_comm]

theorem a_anti (i j : Mode X) : a i * a j + a j * a i = 0 :=
  c_anti _ _ _ _

/-- The same implementation is used for translations and for exchanging
an embedded box with a second Fock space. -/
structure Family (ι σ : Type) [Fintype ι] [DecidableEq ι] [DecidableEq σ] where
  op : σ → Matrix ι ι ℝ
  car : ∀ i j, op i * (op j)ᵀ + (op j)ᵀ * op i = if i = j then 1 else 0
  anti : ∀ i j, op i * op j + op j * op i = 0

namespace Family
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ] (m : Family ι σ)

theorem nil (i : σ) : m.op i * m.op i = 0 := by
  ext a b
  have h := congrArg (fun A : Matrix ι ι ℝ => A a b) (m.anti i i)
  simp only [Matrix.add_apply,Matrix.zero_apply] at h ⊢
  linarith

def diffMode (i j : σ) := m.op i - m.op j
def reflectMode (i j : σ) : Matrix ι ι ℝ := 1 - (diffMode m i j)ᵀ * diffMode m i j

theorem diff_nil (i j : σ) : diffMode m i j * diffMode m i j = 0 := by
  have h : m.op i * m.op i = 0 := m.nil i
  have k : m.op j * m.op j = 0 := m.nil j
  rw [diffMode,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h,k,← neg_eq_of_add_eq_zero_left
    (m.anti i j)]
  abel

theorem diff_anti (i j z : σ) : m.op z * diffMode m i j = -(diffMode m i j * m.op z) := by
  rw [diffMode, Matrix.mul_sub, Matrix.sub_mul, eq_neg_of_add_eq_zero_left (m.anti z i),
    eq_neg_of_add_eq_zero_left (m.anti z j)]
  abel

theorem diff_car (i j z : σ) :
    m.op z * (diffMode m i j)ᵀ + (diffMode m i j)ᵀ * m.op z =
      (if z = i then 1 else 0) - (if z = j then 1 else 0) := by
  rw [diffMode,transpose_sub,Matrix.mul_sub,Matrix.sub_mul,← m.car,← m.car]
  abel

theorem reflect_t (i j : σ) : (reflectMode m i j)ᵀ = reflectMode m i j := by
  rw [reflectMode,transpose_sub, transpose_one, transpose_mul,transpose_transpose]

theorem reflect_diff (i j : σ) : reflectMode m i j * diffMode m i j = diffMode m i j := by
  rw [reflectMode,Matrix.sub_mul,one_mul,mul_assoc,diff_nil,mul_zero,sub_zero]

theorem reflect_sq {i j : σ} (h : i ≠ j) : reflectMode m i j * reflectMode m i j = 1 := by
  have hk : diffMode m i j * (diffMode m i j)ᵀ + (diffMode m i j)ᵀ * diffMode m i j = 1+1 := by
    have h₁ := diff_car m i j i
    have h₂ := diff_car m i j j
    rw [ite_eq_left rfl,ite_eq_right h] at h₁
    rw [ite_eq_right h.symm,ite_eq_left rfl] at h₂
    conv_lhs =>
      lhs; lhs; rw [diffMode]
    conv_lhs =>
      rhs; rhs; rw [diffMode]
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_comm,h₁,h₂]
    abel
  have ha : diffMode m i j * reflectMode m i j = -diffMode m i j := by
    conv_lhs => rhs; rw [reflectMode]
    rw [Matrix.mul_sub,mul_one,← mul_assoc,eq_sub_of_add_eq hk,Matrix.sub_mul,
      Matrix.add_mul,one_mul,mul_assoc,diff_nil,mul_zero]
    abel
  conv_lhs => lhs; rw [reflectMode]
  rw [Matrix.sub_mul,one_mul,mul_assoc,ha, mul_neg,reflectMode]
  abel

theorem reflect_action {i j : σ} (h : i ≠ j) (z : σ) :
    reflectMode m i j * m.op z * reflectMode m i j = m.op (Equiv.swap i j z) := by
  have hc : m.op z * reflectMode m i j = reflectMode m i j * m.op z -
      ((if z = i then (1 : Matrix ι ι ℝ) else 0) - (if z = j then 1 else 0)) * diffMode m i j := by
    rw [reflectMode, ← diff_car, Matrix.mul_sub,mul_one,← mul_assoc,Matrix.add_mul,
      Matrix.sub_mul,one_mul,mul_assoc ((diffMode m i j)ᵀ) (m.op z),diff_anti]
    noncomm_ring
  rw [mul_assoc,hc,Matrix.mul_sub,← mul_assoc,reflect_sq m h,one_mul,Equiv.swap_apply_def]
  by_cases hi : z = i
  · subst z
    simp only [h,↓reduceIte,sub_zero,one_mul,reflect_diff]
    rw [diffMode]
    abel
  by_cases hj : z = j
  · subst z
    simp only [h.symm,↓reduceIte,zero_sub,neg_mul,one_mul,mul_neg,reflect_diff]
    rw [diffMode]
    abel
  simp [hi,hj]

theorem implement [Finite σ] (p : Equiv.Perm σ) :
    ∃ S : Matrix ι ι ℝ, Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ ∀ z, S * m.op z * Sᵀ = m.op (p z) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,by simp,by simp,fun z => by simp⟩
  | swap_mul p i j hij ih =>
    obtain ⟨S,hS,hT,he⟩ := ih
    refine ⟨reflectMode m i j * S,?_,?_,?_⟩
    · rw [transpose_mul, reflect_t, mul_assoc, ← mul_assoc (reflectMode m i j),
        reflect_sq m hij, one_mul, hS]
    · rw [transpose_mul, reflect_t, mul_assoc, ← mul_assoc S, hT, one_mul, reflect_sq m hij]
    · intro z
      rw [transpose_mul,reflect_t, mul_assoc (reflectMode m i j) S, ← mul_assoc,
        mul_assoc (reflectMode m i j), he, Equiv.Perm.mul_apply, reflect_action m hij]

end Family

theorem permute_modes (p : Equiv.Perm (Mode X)) :
    ∃ S : Op X, Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ ∀ z, S * a z * Sᵀ = a (p z) :=
  (show Family (Fock X) (Mode X) from ⟨a,a_car,a_anti⟩).implement p

end AH
