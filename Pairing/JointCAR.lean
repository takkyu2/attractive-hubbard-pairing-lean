module

public import Pairing.Modes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # CAR on the product of two electronic Fock spaces -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker

namespace AH.Copy

variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev Space (X Y : Type) := Fock X × Fock Y
abbrev Matrix2 (X Y : Type) := Matrix (Space X Y) (Space X Y) ℝ
abbrev Labels (X Y : Type) := Mode X ⊕ Mode Y

def grade (X : Type) [Fintype X] : Op X := parity X ⊗ₖ parity X
theorem grade_t (X : Type) [Fintype X] : (grade X)ᵀ = grade X := by
  rw [grade,kron_t,parity_t]

theorem grade_sq (X : Type) [Fintype X] : grade X * grade X = 1 := by
  rw [grade,← mul_kronecker_mul,parity_sq,one_kronecker_one]

theorem grade_anti (i : Mode X) : grade X * a i = -(a i * grade X) := by
  rcases i with ⟨x,s⟩
  cases s <;> simp only [grade,a,c,Bool.false_eq_true,↓reduceIte,
    ← mul_kronecker_mul,one_mul,mul_one,parity_sq,parity_f,kron_neg]
  ext ⟨u,v⟩ ⟨r,t⟩
  simp

theorem grade_anti_t (i : Mode X) : grade X * (a i)ᵀ = -((a i)ᵀ * grade X) := by
  have e := congrArg Matrix.transpose (grade_anti i)
  rw [transpose_mul,transpose_neg,transpose_mul,grade_t] at e
  rw [e,neg_neg]

def aux (X : Type) [Fintype X] (j : Mode Y) : Matrix2 X Y := grade X ⊗ₖ a j
def joint : Labels X Y → Matrix2 X Y
  | .inl i => a i ⊗ₖ 1
  | .inr j => aux X j

theorem joint_anti (i j : Labels X Y) : joint i * joint j + joint j * joint i = 0 := by
  cases i <;> cases j <;> simp only [joint,aux,← mul_kronecker_mul,one_mul,mul_one,grade_sq]
  · rw [← add_kronecker,a_anti,zero_kronecker]
  · rw [grade_anti,kron_neg,add_neg_cancel]
  · rw [grade_anti,kron_neg,neg_add_cancel]
  · rw [← kronecker_add,a_anti,kronecker_zero]

theorem joint_car (i j : Labels X Y) :
    joint i * (joint j)ᵀ + (joint j)ᵀ * joint i = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp only [joint,aux,kron_t,grade_t,transpose_one,
    ← mul_kronecker_mul,one_mul,mul_one,grade_sq]
  · rw [← add_kronecker,a_car]
    split <;> simp [*]
  · rw [grade_anti,kron_neg,add_neg_cancel]; simp
  · rw [grade_anti_t,kron_neg,neg_add_cancel]; simp
  · rw [← kronecker_add,a_car]
    split <;> simp [*]

def family (X Y : Type) [Fintype X] [Fintype Y] : Family (Space X Y) (Labels X Y) :=
  ⟨joint,joint_car,joint_anti⟩

variable (f : Y → X)

def swap : Labels X Y → Labels X Y
  | .inl (x,s) => if h : ∃ y, f y = x then .inr (h.choose,s) else .inl (x,s)
  | .inr (y,s) => .inl (f y,s)

omit [Fintype X] in
theorem outside {x : X} (h : x ∉ Set.range f) (s : Bool) : swap f (.inl (x,s)) = .inl (x,s) := by
  have hn : ¬ ∃ y, f y = x := h
  simp only [swap,dite_eq_right hn]

variable {f} (hf : Function.Injective f)
include hf

omit [Fintype X] in
theorem inside (y : Y) (s : Bool) : swap f (.inl (f y,s)) = .inr (y,s) := by
  have h : ∃ z, f z = f y := ⟨y,rfl⟩
  rw [swap,dite_eq_left h,hf h.choose_spec]

omit [Fintype X] in
theorem swap_inv : Function.Involutive (swap f) := by
  rintro (⟨x,s⟩|⟨y,s⟩)
  · by_cases h : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := h
      rw [inside hf,swap]
    rw [outside f h,outside f h]
  exact inside hf y s

theorem implement :
    ∃ S : Matrix2 X Y, Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧
      ∀ i : Labels X Y, S * joint i * Sᵀ = joint (swap f i) :=
  (family X Y).implement (show Equiv.Perm (Labels X Y) from ⟨swap f,swap f,swap_inv hf,swap_inv hf⟩)

end AH.Copy
