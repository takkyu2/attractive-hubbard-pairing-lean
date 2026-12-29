module

public import Pairing.Matched
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One-body matrices and two-spin lifts on the matched subspace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Strong

variable {X : Type} [Fintype X] {τ : ℝ}

def two (s : ℝ) (A : Single X) : Op X := A ⊗ₖ 1 + s • ((1 : Single X) ⊗ₖ A)

def Short (A : Single X) := ∀ a b, A a b ≠ 0 → count a b = 2

theorem two_entry (s : ℝ) (A : Single X) (a b c d : Bits X) :
    two s A (a,b) (c,d) =
    A a c * (if b = d then 1 else 0) + s * ((if a = c then 1 else 0) * A b d) := by
  simp [two,Matrix.one_apply]

theorem Short.level {A : Single X} (ha : Short A) (s : ℝ)
    (a b c : Bits X) (h : two s A (a,b) (c,c) ≠ 0) : count a b = 2 := by
  by_contra he
  have h₁ : A a b = 0 := by_contra fun hn => he (ha _ _ hn)
  have h₂ : A b a = 0 := by_contra fun hn => he ((count_symm a b).trans (ha _ _ hn))
  rw [two_entry] at h
  by_cases hc : c = b
  · subst c
    by_cases h' : a = b
    · subst a; simp [h₁] at h
    simp [h',h₁] at h
  by_cases h' : a = c
  · subst c; simp [Ne.symm hc,h₂] at h
  simp [h',Ne.symm hc] at h

theorem Short.zero {A : Single X} (ha : Short A) (s : ℝ) :
    matchP X * two s A * matchP X = 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [matchP,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
  by_cases h : a = b
  · subst b
    by_cases h' : c = d
    · subst d
      have h₀ : two s A (a,a) (c,c) = 0 := by
        by_contra hn
        have he := ha.level s _ _ _ hn
        rw [count_self] at he
        norm_num at he
      simp [h₀]
    simp [h']
  simp [h]

theorem Short.inverse {A : Single X} (ha : Short A) (s τ : ℝ) :
    Strong.inverse τ * (two s A * matchP X) = (τ/2)⁻¹ • (two s A * matchP X) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [matchP,Strong.inverse,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,
    smul_eq_mul]
  by_cases e : c = d
  · subst d
    by_cases h : two s A (a,b) (c,c) = 0
    · simp [h]
    rw [ha.level s _ _ _ h,show τ/4*2 = τ/2 by ring,Matrix.mul_diagonal]
  simp [e]

theorem product (s t : ℝ) (A B : Single X) (a b : Bits X) :
    (two s A * two t B) (a,a) (b,b) =
      (1+s*t) * (A*B) a b * (if a = b then 1 else 0) + (s+t) * A a b * B a b := by
  simp only [two,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    ← mul_kronecker_mul,mul_one,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    kronecker_apply,Matrix.one_apply]
  ring

theorem compress (A : Op X) (a b : Bits X) :
    (matchP X * A * matchP X) (a,a) (b,b) = A (a,a) (b,b) := by
  rw [matchP,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp

theorem unmatched (A : Op X) (a b c d : Bits X) (h : a ≠ b ∨ c ≠ d) :
    (matchP X * A * matchP X) (a,b) (c,d) = 0 := by
  rw [matchP,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases h with h|h <;> simp [h]

end AH.Strong
