module

public import Pairing.LiftedLimit
public import Pairing.Ordering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection to locally matched occupations in the electronic Fock space -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Strong
open GibbsTrace Slow

variable {X : Type} [Fintype X]

def count (a b : Bits X) : ℝ := ∑ x, if a x = b x then (0:ℝ) else 1

def matchP (X : Type) [Fintype X] : Op X :=
  diagonal (fun z => if z.1 = z.2 then (1:ℝ) else 0)

def gap (τ : ℝ) : Op X := (τ/4) • defects X

def inverse (τ : ℝ) : Op X :=
  diagonal (fun z => (τ/4 * count z.1 z.2)⁻¹)

theorem count_self (a : Bits X) : count a a = 0 := by simp [count]

theorem count_symm (a b : Bits X) : count a b = count b a := by
  unfold count
  exact sum_congr rfl fun x _ => by simp only [eq_comm (a := a x)]

theorem count_pos {a b : Bits X} (h : a ≠ b) : 0 < count a b := by
  obtain ⟨z,hz⟩ : ∃ z, a z ≠ b z := by by_contra! h'; exact h (funext h')
  exact sum_pos' (fun _ _ => by split <;> simp)
    ⟨z,mem_univ z,by simp [hz]⟩

theorem count_flip (a : Bits X) {x y : X} (h : x ≠ y) :
    count a (flip y (flip x a)) = 2 := by
  have he (z : X) :
      (if a z = flip y (flip x a) z then (0:ℝ) else 1) =
        (if z = x then (1:ℝ) else 0) + if z = y then 1 else 0 := by
    by_cases e : z = x
    · subst z
      rw [flip_off _ h,flip_at]
      cases a x <;> simp [h]
    by_cases f : z = y
    · subst z
      rw [flip_at,flip_off _ e]
      cases a y <;> simp [e]
    simp [flip_off _ f,flip_off _ e,e,f]
  simp only [count,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,one_add_one_eq_two]

theorem defects_diag :
    defects X = diagonal (fun z : Fock X => count z.1 z.2) := by
  have he (x : X) : mismatch x = diagonal (fun z : Fock X =>
      if z.1 x = z.2 x then (0:ℝ) else 1) := by
    simp only [mismatch,sing,num_diag,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true]
    rw [← Matrix.diagonal_one,diagonal_sub,diagonal_sub,
      diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add]
    congr 1
    funext z
    cases z.1 x <;> cases z.2 x <;> simp
  ext a b
  by_cases e : a = b <;> simp [defects,he,Matrix.sum_apply,e,count]

theorem gap_diag (τ : ℝ) :
    gap (X := X) τ = diagonal (fun z : Fock X => τ/4 * count z.1 z.2) := by
  rw [gap,defects_diag,← diagonal_smul]
  rfl

theorem idem : matchP X * matchP X = matchP X := by
  rw [matchP,diagonal_mul_diagonal]
  congr 1; funext z; split <;> simp

theorem gap_split {τ : ℝ} (ht : 0 < τ) :
    Split (gap τ) (matchP X) (inverse τ) := by
  refine ⟨idem,?_,?_,?_,?_⟩ <;> rw [gap_diag,matchP]
  · rw [diagonal_mul_diagonal]
    ext z w
    by_cases e : z.1 = z.2 <;> simp [diagonal_apply,e,count_self]
  · rw [diagonal_mul_diagonal]
    ext z w
    by_cases e : z.1 = z.2 <;> simp [diagonal_apply,e,count_self]
  all_goals
    rw [inverse,diagonal_mul_diagonal,← Matrix.diagonal_one,diagonal_sub]
    congr 1; funext z
    by_cases e : z.1 = z.2
    · simp [e,count_self]
    · have h := count_pos e
      rw [ite_eq_right e,sub_zero]
      first | exact mul_inv_cancel₀ (by positivity) | exact inv_mul_cancel₀ (by positivity)

theorem gap_positive {τ : ℝ} (ht : 0 < τ) :
    PositiveDiagonal (gap τ + matchP X) := by
  rw [gap_diag,matchP,diagonal_add]
  refine ⟨_,rfl,fun z => ?_⟩
  by_cases h : z.1 = z.2
  · simp [h,count_self]
  rw [ite_eq_right h,add_zero]
  exact mul_pos (by positivity) (count_pos h)

end AH.Strong
