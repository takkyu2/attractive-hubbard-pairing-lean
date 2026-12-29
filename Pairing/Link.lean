module

public import Pairing.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# The square of a physical bond

A forward hop of each spin is a pair hop. The opposite orientations
exchange two singly occupied sites. Both channels matter.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH
open GibbsTrace

variable {X : Type} [Fintype X]

def siteN (x : X) := num false x + num true x
def jump (s : Bool) (x y : X) := hop s x y + hop s y x
def link (x y : X) := jump false x y + jump true x y
def exchange (x y : X) := hop false x y * hop true y x
def countBoth (x y : X) := pair x x * pair y y
def pairGrad (x y : X) := (b x - b y)ᵀ * (b x - b y)
def pairEnergy (x y : X) := pairGrad x y + (countBoth x y + countBoth x y)

variable {x y : X}

theorem jump_t (s : Bool) (x y : X) : (jump s x y)ᵀ = jump s x y := by
  rw [jump,transpose_add,hop_t,hop_t,add_comm]

theorem link_t (x y : X) : (link x y)ᵀ = link x y := by
  rw [link,transpose_add,jump_t,jump_t]

theorem link_symm (x y : X) : link x y = link y x := by
  simp only [link,jump,add_comm]

theorem hop_source (s : Bool) (h : x ≠ y) :
    num s y * hop s x y = 0 ∧ hop s x y * num s y = hop s x y := by
  obtain ⟨h₁,h₂⟩ := hop_target s h.symm
  have he := congrArg Matrix.transpose h₁
  have hf := congrArg Matrix.transpose h₂
  rw [transpose_mul,hop_t,(num_symm ..).eq] at he
  rw [transpose_mul,hop_t,(num_symm ..).eq,transpose_zero] at hf
  exact ⟨hf,he⟩

theorem hop_nil (s : Bool) (h : x ≠ y) : hop s x y * hop s x y = 0 := by
  have hu := hop_target s h
  conv_lhs => rhs; rw [← hu.1]
  rw [← mul_assoc,hu.2,zero_mul]

theorem hop_return (s : Bool) (h : x ≠ y) :
    hop s x y * hop s y x = num s x - num s x * num s y := by
  rw [hop,hop,mul_assoc,← mul_assoc (c s y),c_ct, Matrix.sub_mul,one_mul,Matrix.mul_sub,
    commute_n_c (s:=s) (r:=s) (x:=y) (y:=x) (by simp [h]),← mul_assoc]
  rfl

theorem jump_sq (s : Bool) (h : x ≠ y) :
    jump s x y * jump s x y =
    num s x + num s y - (num s x * num s y + num s x * num s y) := by
  rw [jump, Matrix.add_mul,Matrix.mul_add,Matrix.mul_add, hop_nil _ h,hop_nil _ h.symm,
    hop_return _ h,hop_return _ h.symm,commute_n s s y x]
  abel

theorem hop_colors (x y z w : X) : Commute (hop false x y) (hop true z w) := by
  rw [Commute,SemiconjBy,hop_up,hop_down,← mul_kronecker_mul,← mul_kronecker_mul]
  simp

theorem hop_both (x y : X) : hop false x y * hop true x y = pair x y := by
  rw [hop_up,hop_down,← mul_kronecker_mul,mul_one,one_mul,pair_tensor]

theorem exchange_t (x y : X) : (exchange x y)ᵀ = exchange y x := by
  rw [exchange,transpose_mul,hop_t,hop_t,← (hop_colors ..).eq]; rfl

theorem jump_cross (x y : X) :
    jump false x y * jump true x y =
      pair x y + pair y x + (exchange x y + exchange y x) := by
  rw [jump,jump,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hop_both,hop_both,exchange,exchange]
  abel

theorem jump_comm (x y : X) : Commute (jump false x y) (jump true x y) :=
  ((hop_colors ..).add_right (hop_colors ..)).add_left
    ((hop_colors ..).add_right (hop_colors ..))

theorem link_sq (h : x ≠ y) :
    link x y * link x y =
    siteN x + siteN y -
      (num false x * num false y + num false x * num false y) -
      (num true x * num true y + num true x * num true y) +
      ((pair x y + pair y x) + (pair x y + pair y x)) +
      ((exchange x y + exchange y x) + (exchange x y + exchange y x)) := by
  rw [link,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,← (jump_comm x y).eq,
    jump_sq _ h,jump_sq _ h,jump_cross,siteN,siteN]
  abel

theorem exchange_left (h : x ≠ y) :
    sing false x * exchange x y = exchange x y := by
  rw [sing, Bool.not_false, exchange,mul_assoc, Matrix.sub_mul,one_mul,
    (hop_colors ..).eq,← mul_assoc (num true x), (hop_source _ h.symm).1,
    zero_mul,sub_zero,← (hop_colors ..).eq, ← mul_assoc,(hop_target _ h).1]

theorem exchange_right (h : x ≠ y) : exchange x y * sing true x = exchange x y := by
  rw [sing, Bool.not_true, exchange,← mul_assoc,mul_assoc (hop false x y),
    (hop_source _ h.symm).2,Matrix.mul_sub,mul_one,(hop_colors ..).eq,
    mul_assoc,(hop_target _ h).2,mul_zero,sub_zero]

theorem pairGrad_eq (x y : X) :
    pairGrad x y = pair x x + pair y y - (pair x y + pair y x) := by
  rw [pairGrad,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [pair]
  abel

theorem pairGrad_symm (x y : X) : pairGrad x y = pairGrad y x := by
  rw [pairGrad_eq,pairGrad_eq,add_comm (pair x x),add_comm (pair x y)]

theorem pair_comm (x y : X) : Commute (pair x x) (pair y y) := by
  rw [← num_eq,← num_eq]
  have h (s r : Bool) : Commute (num s x) (num r y) := commute_n ..
  exact ((h _ _).mul_right (h _ _)).mul_left ((h _ _).mul_right (h _ _))

theorem count_symm (x y : X) : countBoth x y = countBoth y x := (pair_comm x y).eq

theorem energy_symm (x y : X) : pairEnergy x y = pairEnergy y x := by
  rw [pairEnergy,pairEnergy,pairGrad_symm,count_symm]

theorem odd_link (h : x ≠ y) : OddAt x (link x y) :=
  ((odd_hop _ h).add (odd_hop' _ h.symm)).add ((odd_hop _ h).add (odd_hop' _ h.symm))

theorem even_link {z : X} (hx : x ≠ z) (hy : y ≠ z) : Commute (mismatch z) (link x y) :=
  ((even_hop _ hx hy).add_right (even_hop _ hy hx)).add_right
    ((even_hop _ hx hy).add_right (even_hop _ hy hx))

theorem link_bound (x y : X) : Bound (link x y) 4 := by
  rw [show (4:ℝ) = 1+1+(1+1) by norm_num]
  exact ((hop_bound ..).add (hop_bound ..)).add ((hop_bound ..).add (hop_bound ..))

end AH
