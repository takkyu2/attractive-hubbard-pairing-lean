module

public import Pairing.Localize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Change of mode order for the pair reference Hamiltonian

The diagonal sign counts the inversions in passing from the spin-first
order to the site-first order. In the new basis a pair annihilation has
entries zero or one. No sign claim about individual hops is needed.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH

variable {X : Type} [Fintype X]

def shuffle (s : Fock X) := ∏ x, if s.1 x then phase x s.2 else 1
def orderSign (X : Type) [Fintype X] : Op X := diagonal shuffle
def bothFlip (x : X) (s : Fock X) : Fock X := (flip x s.1, flip x s.2)
def emptySite (x : X) (s : Fock X) := s.1 x = false ∧ s.2 x = false
def filled (x : X) (s : Fock X) := s.1 x = true ∧ s.2 x = true

@[simp] theorem shuffle_sq (s : Fock X) : shuffle s * shuffle s = 1 := by
  rw [shuffle,← prod_mul_distrib]
  apply prod_eq_one
  intro x _
  split <;> simp

theorem shuffle_flip (x : X) (s : Fock X) (h : s.1 x = false) :
    shuffle (bothFlip x s) = phase x s.2 * (shuffle s *
      ((∏ y, sign (s.1 y)) * phase x s.1)) := by
  let r := Fintype.equivFin X
  have he (y : X) :
      (if flip x s.1 y then phase y (flip x s.2) else 1) =
      (if y = x then phase x s.2 else 1) * ((if s.1 y then phase y s.2 else 1) *
      (sign (s.1 y) * if r y < r x then sign (s.1 y) else 1)) := by
    by_cases hy : y = x
    · subst y; simp [h,sign]
    have hn : r y ≠ r x := r.injective.ne hy
    rw [flip_off _ hy,phase_flip,ite_eq_right hy]
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [ite_eq_left hl,ite_eq_right (not_lt.mpr hl.le),sign_sq,one_mul,mul_one]
    rw [ite_eq_right (not_lt.mpr hl.le),ite_eq_left hl]
    cases hv : s.1 y <;> simp [sign]
  have eq := prod_congr (s₁ := univ) rfl (fun y _ => he y)
  simp only [prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at eq
  exact eq

theorem order_t (X : Type) [Fintype X] : (orderSign X)ᵀ = orderSign X := diagonal_transpose _

theorem order_sq (X : Type) [Fintype X] : orderSign X * orderSign X = 1 := by
  rw [orderSign,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  exact shuffle_sq _

def reorder (X : Type) [Fintype X] : OrthMap X :=
  orth (orderSign X) (by rw [order_t,order_sq]) (by rw [order_t,order_sq])

theorem reorder_eq (B : Op X) :
    (reorder X).act B = orderSign X * B * orderSign X := by
  change orderSign X * B * (orderSign X)ᵀ = _
  rw [order_t]

theorem reorder_twice (B : Op X) : (reorder X).act ((reorder X).act B) = B := by
  rw [reorder_eq,reorder_eq,← mul_assoc,← mul_assoc,order_sq,one_mul,mul_assoc,order_sq,mul_one]

theorem reorder_diag (g : Fock X → ℝ) : (reorder X).act (diagonal g) = diagonal g := by
  rw [reorder_eq,orderSign,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_right_comm,shuffle_sq,one_mul]

def q (x : X) := (reorder X).act (b x)

theorem b_entry (x : X) (s r : Fock X) :
    b x s r = if emptySite x s ∧ bothFlip x s = r then
      ((∏ y, sign (s.1 y)) * phase x s.1) * phase x s.2 else 0 := by
  rcases s with ⟨a,d⟩
  rcases r with ⟨c',e⟩
  rw [b,c,c,ite_eq_left rfl,ite_eq_right (by simp),← mul_kronecker_mul,mul_one,
    kronecker_apply,parity,diagonal_mul,f_entry,f_entry]
  simp only [emptySite,bothFlip,Prod.mk.injEq]
  cases ha : a x <;> cases hd : d x <;> simp
  split_ifs <;> simp_all

theorem q_entry (x : X) (s r : Fock X) :
    q x s r = if emptySite x s ∧ bothFlip x s = r then 1 else 0 := by
  rw [q,reorder_eq,orderSign,mul_diagonal,diagonal_mul,b_entry]
  split
  · rename_i h
    rw [← h.2,shuffle_flip x s h.1.1]
    have he : (∏ y, sign (s.1 y)) * (∏ y, sign (s.1 y)) = 1 := by
      simp only [← prod_mul_distrib,sign_sq,prod_const_one]
    calc
      _ = (shuffle s * shuffle s) * ((∏ y, sign (s.1 y)) * (∏ y, sign (s.1 y))) *
          (phase x s.1 * phase x s.1) * (phase x s.2 * phase x s.2) := by ring
      _ = 1 := by rw [shuffle_sq,he,phase_sq,phase_sq]; norm_num
  simp

theorem num_diag (s : Bool) (x : X) :
    num s x = diagonal fun a : Fock X => if (if s then a.2 else a.1) x then 1 else 0 := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  cases s <;> simp only [num_up,num_down,kronecker_apply,Matrix.one_apply,occ,
    diagonal_apply,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> simp_all

theorem pair_diag (x : X) : pair x x = diagonal fun a => if filled x a then 1 else 0 := by
  rw [← num_eq,num_diag,num_diag,diagonal_mul_diagonal]
  congr 1
  funext i
  cases h : i.1 x <;> cases k : i.2 x <;> simp [h,k,filled]

theorem reorder_num (s : Bool) (x : X) : (reorder X).act (num s x) = num s x := by
  rw [num_diag,reorder_diag]

theorem reorder_pair (x : X) : (reorder X).act (pair x x) = pair x x := by
  rw [pair_diag,reorder_diag]

theorem reorder_double (X : Type) [Fintype X] : (reorder X).act (double X) = double X := by
  simp only [double,num_eq,map_sum,reorder_pair]

theorem reorder_N (X : Type) [Fintype X] : (reorder X).act (N X) = N X := by
  simp only [N,map_sum,map_add,reorder_num]

theorem reorder_defects (X : Type) [Fintype X] : (reorder X).act (defects X) = defects X := by
  rw [defects_eq,map_sub,map_add,reorder_double,reorder_N]

end AH
