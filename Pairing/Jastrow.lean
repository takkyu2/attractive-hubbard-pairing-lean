module

public import Pairing.Ket
public import Pairing.Ordering
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A Jastrow trial vector on the exact paired subspace

The product in the amplitude runs over ordered distinct sites. Hence
the ratio under insertion contains the square of the environment factor.
The sign is the change of Fock order, not a choice of sign for the hops.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Jastrow

variable {X : Type} [Fintype X] (f : X → X → ℝ) (r : ℝ)

structure Profile (f : X → X → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ f x y
  le : ∀ x y, f x y ≤ 1
  sym : ∀ x y, f x y = f y x
  zero : ∀ x, f x x = 0

def factor (x : X) (a : Bits X) (y : X) : ℝ := if a y then f x y else 1
def field (x : X) (a : Bits X) := ∏ y, factor f x a y
def linkWeight (a : Bits X) (y z : X) :=
  if y ≠ z ∧ a y = true ∧ a z = true then f y z else 1
def amplitude (a : Bits X) :=
  (∏ y, if a y then r else 1) * ∏ y, ∏ z, linkWeight f a y z
def raw : Ket X := Matrix.of fun s _ => if s.1 = s.2 then amplitude f r s.1 else 0
def vector := orderSign X * raw f r

theorem vector_entry (s : Fock X) :
    vector f r s () = shuffle s * if s.1 = s.2 then amplitude f r s.1 else 0 := by
  rw [vector,orderSign,diagonal_mul]; rfl

theorem paired : Paired (vector f r) := by
  intro x
  ext ⟨a,b⟩ j
  cases j
  simp only [mismatch_expand false,Bool.not_false,num_diag,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,vector_entry,
    Bool.false_eq_true,↓reduceIte,Matrix.zero_apply]
  by_cases e : a = b
  · subst b; by_cases h : a x = true <;> simp [h]
  simp [e]

theorem positive : 0 < mass (vector f r) := by
  have e : amplitude f r (fun _ => false) = 1 := by simp [amplitude,linkWeight]
  rw [mass_sum]
  apply lt_of_lt_of_le _ (single_le_sum (fun a _ => sq_nonneg (vector f r a ())) (mem_univ (vac X)))
  simp [vector_entry,vac,e,shuffle]

variable {f} (hf : Profile f)
include hf

omit [Fintype X] in
theorem factor_nn (x : X) (a : Bits X) (y : X) : 0 ≤ factor f x a y := by
  unfold factor; split; exact hf.pos ..; exact zero_le_one

omit [Fintype X] in
theorem factor_le (x : X) (a : Bits X) (y : X) : factor f x a y ≤ 1 := by
  unfold factor; split; exact hf.le ..; exact le_rfl

theorem field_nn (x : X) (a : Bits X) : 0 ≤ field f x a :=
  prod_nonneg fun y _ => factor_nn hf x a y

theorem field_le (x : X) (a : Bits X) : field f x a ≤ 1 :=
  prod_le_one₀ (fun y _ => factor_nn hf x a y) (fun y _ => factor_le hf x a y)

theorem field_le_factor (x : X) (a : Bits X) (y : X) (hy : a y = true) :
    field f x a ≤ f x y := by
  rw [field,← mul_prod_erase _ _ (mem_univ y),show factor f x a y = f x y by simp [factor,hy]]
  exact mul_le_of_le_one_right (hf.pos ..)
    (prod_le_one₀ (fun z _ => factor_nn hf x a z) (fun z _ => factor_le hf x a z))

theorem field_zero (x : X) (a : Bits X) (h : a x = true) : field f x a = 0 :=
  le_antisymm ((field_le_factor hf x a x h).trans_eq (hf.zero x)) (field_nn hf x a)

omit [Fintype X] in
theorem insert_weight (x : X) (a : Bits X) (h : a x = false) (y z : X) :
    linkWeight f (flip x a) y z = linkWeight f a y z *
      (if y = x then factor f x a z else 1) * (if z = x then factor f x a y else 1) := by
  by_cases hy : y = x
  · subst y
    by_cases hz : z = x
    · subst z; simp [linkWeight,factor,h]
    simp [linkWeight,factor,h,hz,Ne.symm hz,flip_off _ hz]
  by_cases hz : z = x
  · subst z; simp [linkWeight,factor,h,hy,flip_off _ hy,hf.sym y x]
  simp [linkWeight,hy,hz,flip_off _ hy,flip_off _ hz]

theorem insert_amplitude (x : X) (a : Bits X) (h : a x = false) :
    amplitude f r (flip x a) = (r * field f x a ^ 2) * amplitude f r a := by
  have he (y : X) : (if flip x a y then r else 1) =
      (if y = x then r else 1) * (if a y then r else 1) := by
    by_cases e : y = x
    · subst y; simp [h]
    simp [e,flip_off _ e]
  have h1 : (∏ y, ∏ z, if y = x then factor f x a z else 1) = field f x a := by
    rw [prod_comm]
    simp only [prod_ite_eq',mem_univ,ite_true,field]
  simp only [amplitude,he,insert_weight hf x a h,prod_mul_distrib,
    prod_ite_eq',mem_univ,ite_true,h1]
  unfold field
  ring

theorem raw_action (x : X) (s : Fock X) :
    (q x * raw f r) s () = (r * field f x s.1 ^ 2) * raw f r s () := by
  have e : (q x * raw f r) s () =
      if emptySite x s then raw f r (bothFlip x s) () else 0 := by
    by_cases h : emptySite x s <;> simp [Matrix.mul_apply,q_entry,h]
  rw [e]
  rcases s with ⟨a,b⟩
  have he : flip x a = flip x b ↔ a = b := (flip_eq.trans (by simp [eq_comm]))
  by_cases hab : a = b
  · subst b
    cases h : a x
    · simp [raw,emptySite,bothFlip,h,insert_amplitude r hf x a h]
    simp [raw,emptySite,h,field_zero hf x a h]
  simp [raw,bothFlip,he,hab]

theorem remove (x : X) (s : Fock X) :
    (b x * vector f r) s () = (r * field f x s.1 ^ 2) * vector f r s () := by
  have he : b x * vector f r = orderSign X * (q x * raw f r) := by
    rw [q,reorder_eq,vector,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,order_sq,Matrix.one_mul]
  rw [he,vector,orderSign,diagonal_mul,diagonal_mul,raw_action r hf]
  ring

end AH.Jastrow
