module

public import Pairing.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The signed occupation representation and both spins of the CAR -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
open scoped Kronecker

namespace AH

variable {X : Type}

@[simp] theorem flip_at (a : Bits X) (x : X) : flip x a x = !a x :=
  Function.update_self ..

theorem flip_off (a : Bits X) {x y : X} (h : y ≠ x) : flip x a y = a y :=
  Function.update_of_ne h ..

@[simp] theorem flip_twice (x : X) (a : Bits X) : flip x (flip x a) = a := by
  funext z
  by_cases e : z = x
  · simp [e]
  rw [flip_off _ e, flip_off _ e]

theorem flip_eq {x : X} {a d : Bits X} : flip x a = d ↔ flip x d = a :=
  ⟨fun h => h ▸ flip_twice x a, fun h => h ▸ flip_twice x d⟩

theorem flip_comm {x y : X} (e : x ≠ y) (a : Bits X) :
    flip x (flip y a) = flip y (flip x a) := by
  funext z
  by_cases h : z = x
  · rw [h, flip_off _ e, flip_at, flip_at, flip_off _ e]
  by_cases k : z = y
  · rw [k, flip_off _ e.symm, flip_at, flip_at, flip_off _ e.symm]
  rw [flip_off _ h, flip_off _ k, flip_off _ k, flip_off _ h]

@[simp] theorem sign_not (v : Bool) : sign (!v) = -sign v := by cases v <;> simp [sign]
@[simp] theorem sign_sq (v : Bool) : sign v * sign v = 1 := by cases v <;> simp [sign]
@[simp] theorem abs_sign (v : Bool) : |sign v| = 1 := by cases v <;> simp [sign]

variable [Fintype X]

@[simp] theorem phase_sq (x : X) (a : Bits X) : phase x a * phase x a = 1 := by
  rw [phase, ← prod_mul_distrib]
  apply prod_eq_one
  intro y _
  split <;> simp

@[simp] theorem abs_phase (x : X) (a : Bits X) : |phase x a| = 1 := by
  rw [phase, Finset.abs_prod]
  apply prod_eq_one
  intro y _
  split <;> simp

theorem phase_flip (x y : X) (a : Bits X) :
    phase x (flip y a) = if Fintype.equivFin X y < Fintype.equivFin X x
      then -phase x a else phase x a := by
  unfold phase
  rw [← mul_prod_erase _ _ (mem_univ y), ← mul_prod_erase _ (fun z : X =>
    if Fintype.equivFin X z < Fintype.equivFin X x then sign (a z) else 1) (mem_univ y)]
  have hp : (∏ z ∈ univ.erase y,
      if Fintype.equivFin X z < Fintype.equivFin X x then sign (flip y a z) else 1) =
      ∏ z ∈ univ.erase y,
      if Fintype.equivFin X z < Fintype.equivFin X x then sign (a z) else 1 := by
    apply prod_congr rfl
    intro z hz
    rw [flip_off a (mem_erase.mp hz).1]
  rw [hp, flip_at, sign_not]
  split <;> simp

@[simp] theorem phase_self (x : X) (a : Bits X) : phase x (flip x a) = phase x a := by
  simp [phase_flip]

theorem phase_exchange {x y : X} (h : x ≠ y) (a : Bits X) :
    phase x a * phase y (flip x a) = -(phase y a * phase x (flip y a)) := by
  rw [phase_flip, phase_flip]
  rcases lt_or_gt_of_ne ((Fintype.equivFin X).injective.ne h) with e|e <;>
    simp only [e, not_lt_of_ge e.le, ite_true, ite_false] <;> ring

theorem parity_change (a : Bits X) (x : X) :
    (∏ z, sign (flip x a z)) = -(∏ z, sign (a z)) := by
  rw [← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ (fun z => sign (a z)) (mem_univ x),
    flip_at, sign_not, neg_mul]
  congr 2
  apply prod_congr rfl
  intro z hz
  rw [flip_off a (mem_erase.mp hz).1]

theorem f_entry (x : X) (a d : Bits X) :
    f x a d = (if a x then 0 else phase x a) * (if flip x a = d then 1 else 0) := by
  cases ha : a x <;> simp [f, ha]

theorem ft_entry (x : X) (a d : Bits X) :
    (f x)ᵀ a d = (if a x then phase x a else 0) * (if flip x a = d then 1 else 0) := by
  rw [transpose_apply, f_entry]
  simp only [flip_eq (x := x) (a := d) (d := a)]
  by_cases h : flip x a = d
  · subst d
    cases ha : a x <;> simp [ha]
  simp [h]

theorem f_row (x : X) (M : Single X) (a d : Bits X) :
    (f x * M) a d = (if a x then 0 else phase x a) * M (flip x a) d := by
  simp [Matrix.mul_apply, f_entry, ite_mul]

theorem ft_row (x : X) (M : Single X) (a d : Bits X) :
    ((f x)ᵀ * M) a d = (if a x then phase x a else 0) * M (flip x a) d := by
  simp only [Matrix.mul_apply, ft_entry, mul_assoc, ite_mul, one_mul, zero_mul]
  simp

def occ (x : X) : Single X := diagonal fun a => if a x then 1 else 0

theorem ft_f (x : X) : (f x)ᵀ * f x = occ x := by
  ext a d
  rw [ft_row, f_entry, flip_at, phase_self, flip_twice, ← mul_assoc, occ, diagonal_apply]
  by_cases e : a = d
  · subst d
    cases a x <;> simp
  simp [e]

theorem f_ft (x : X) : f x * (f x)ᵀ = 1 - occ x := by
  ext a d
  rw [f_row, ft_entry, flip_at, phase_self, flip_twice, ← mul_assoc, Matrix.sub_apply, Matrix.one_apply,
    occ, diagonal_apply]
  by_cases e : a = d
  · subst d
    cases a x <;> simp
  simp [e]

theorem f_nil (x : X) : f x * f x = 0 := by
  ext a d
  rw [f_row, f_entry, flip_at]
  cases h : a x <;> simp

theorem f_anti (x y : X) : f x * f y + f y * f x = 0 := by
  by_cases h : x = y
  · rw [h, f_nil, zero_add]
  ext a d
  rw [Matrix.add_apply, f_row, f_row, f_entry, f_entry, flip_off _ (Ne.symm h), flip_off _ h,
    flip_comm h, ← mul_assoc, ← mul_assoc]
  cases a x <;> cases a y <;> simp [phase_exchange h a]
  split <;> simp

theorem f_car (x y : X) :
    f x * (f y)ᵀ + (f y)ᵀ * f x = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [h, f_ft, ft_f, sub_add_cancel, ite_eq_left rfl]
  rw [ite_eq_right h]
  ext a d
  rw [Matrix.add_apply, f_row, ft_row, ft_entry, f_entry, flip_off _ (Ne.symm h), flip_off _ h,
    flip_comm h, ← mul_assoc, ← mul_assoc]
  cases a x <;> cases a y <;> simp [phase_exchange h a]
  split <;> simp

@[simp] theorem parity_t (X : Type) [Fintype X] : (parity X)ᵀ = parity X :=
  diagonal_transpose _

@[simp] theorem parity_sq (X : Type) [Fintype X] : parity X * parity X = 1 := by
  rw [parity, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  simp only [← prod_mul_distrib, sign_sq, prod_const_one]

theorem parity_f (x : X) : parity X * f x = -(f x * parity X) := by
  ext a d
  rw [Matrix.neg_apply, parity, diagonal_mul, mul_diagonal, f_entry]
  by_cases h : flip x a = d
  · subst d
    rw [parity_change]
    ring
  simp [h]

theorem parity_ft (x : X) : parity X * (f x)ᵀ = -((f x)ᵀ * parity X) := by
  have h := congrArg Matrix.transpose (parity_f x)
  rw [transpose_mul, transpose_neg, transpose_mul, parity_t] at h
  rw [h, neg_neg]

theorem kron_t {ι κ : Type} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

theorem kron_neg {ι κ : Type} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp

theorem c_anti (s r : Bool) (x y : X) : c s x * c r y + c r y * c s x = 0 := by
  cases s <;> cases r <;> simp only [c, Bool.false_eq_true, ite_false, ite_true,
    ← mul_kronecker_mul, mul_one, one_mul, parity_sq]
  · rw [← add_kronecker, f_anti, zero_kronecker]
  · rw [parity_f, kron_neg, add_neg_cancel]
  · rw [parity_f, kron_neg, neg_add_cancel]
  · rw [← kronecker_add, f_anti, kronecker_zero]

theorem c_car (s r : Bool) (x y : X) :
    c s x * (c r y)ᵀ + (c r y)ᵀ * c s x = if s = r ∧ x = y then 1 else 0 := by
  cases s <;> cases r <;> simp only [c, Bool.false_eq_true, ite_false, ite_true, kron_t,
    transpose_one, parity_t, ← mul_kronecker_mul, mul_one, one_mul, parity_sq]
  · rw [← add_kronecker, f_car]
    split <;> simp [*]
  · rw [parity_f, kron_neg, add_neg_cancel]; simp
  · rw [parity_ft, kron_neg, neg_add_cancel]; simp
  · rw [← kronecker_add, f_car]
    split <;> simp [*]

def transfer (x y : X) := (f x)ᵀ * f y

theorem hop_up (x y : X) : hop false x y = transfer x y ⊗ₖ 1 := by
  simp only [hop,c,Bool.false_eq_true,ite_false,kron_t,transpose_one,← mul_kronecker_mul,
    mul_one,transfer]

theorem hop_down (x y : X) : hop true x y = 1 ⊗ₖ transfer x y := by
  simp only [hop,c,ite_true,kron_t,parity_t,← mul_kronecker_mul,parity_sq,transfer]

theorem num_up (x : X) : num false x = occ x ⊗ₖ 1 := by
  change hop false x x = _
  rw [hop_up, transfer, ft_f]

theorem num_down (x : X) : num true x = 1 ⊗ₖ occ x := by
  change hop true x x = _
  rw [hop_down, transfer, ft_f]

theorem pair_tensor (x y : X) : pair x y = transfer x y ⊗ₖ transfer x y := by
  simp only [pair,b,c,Bool.false_eq_true,ite_false,ite_true,kron_t,
    parity_t,← mul_kronecker_mul,mul_one,transpose_mul,transfer]
  rw [mul_assoc, ← mul_assoc (parity X), parity_sq, one_mul]

end AH
