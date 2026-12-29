module

public import Pairing.Equilibrium
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Real diagonal changes of basis

A matrix element of charge q changes the linear functional v by q.
The transform acts on matrices of arbitrary sign.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Kronecker

namespace AH
section General
variable {ι : Type} {v : ι → ℝ} {A B : Matrix ι ι ℝ} {p q : ℝ}

def Shift (v : ι → ℝ) (A : Matrix ι ι ℝ) (q : ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 → v i - v j = q

theorem Shift.transpose (h : Shift v A p) : Shift v Aᵀ (-p) := by
  intro i j e
  rw [← h j i e, neg_sub]

theorem Shift.mul [Fintype ι] (h : Shift v A p) (k : Shift v B q) :
    Shift v (A * B) (p+q) := by
  intro i j e
  rw [Matrix.mul_apply] at e
  obtain ⟨l, _, hl⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hl
  rw [← h i l ha, ← k l j hb, sub_add_sub_cancel]

theorem Shift.add (h : Shift v A p) (k : Shift v B p) :
    Shift v (A+B) p := by
  intro i j he
  by_cases e : A i j = 0
  · exact k i j (by simpa only [Matrix.add_apply,e,zero_add] using he)
  exact h i j e

theorem Shift.tensor (h : Shift v A p) (k : Shift v B q) :
    Shift (fun a : ι × ι => v a.1 + v a.2) (A ⊗ₖ B) (p+q) := by
  rintro ⟨a,b⟩ ⟨d,e⟩ hne
  rw [kronecker_apply] at hne
  obtain ⟨u,w⟩ := mul_ne_zero_iff.mp hne
  rw [← h a d u, ← k b e w]
  dsimp
  ring

variable [DecidableEq ι]
theorem shift_diag (v d : ι → ℝ) : Shift v (diagonal d) 0 := by
  intro i j h
  by_cases he : i = j
  · rw [he,sub_self]
  exact False.elim (h (diagonal_apply_ne _ he))

theorem shift_one (v : ι → ℝ) : Shift v (1 : Matrix ι ι ℝ) 0 := by
  rw [← diagonal_one]
  exact shift_diag _ _

variable [Fintype ι]

def gaugeUnit (v : ι → ℝ) : (Matrix ι ι ℝ)ˣ where
  val := diagonal fun i => Real.exp (v i)
  inv := diagonal fun i => Real.exp (-v i)
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp [← Real.exp_add]
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp [← Real.exp_add]

def gauge (v : ι → ℝ) (A : Matrix ι ι ℝ) :=
  (gaugeUnit v).val * A * (gaugeUnit v).inv

theorem gauge_apply (v : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    gauge v A i j = Real.exp (v i - v j) * A i j := by
  simp only [gauge, gaugeUnit, mul_diagonal, diagonal_mul, sub_eq_add_neg, Real.exp_add]
  ring

theorem Shift.gauge_eq (h : Shift v A q) : gauge v A = Real.exp q • A := by
  ext i j
  rw [gauge_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases e : A i j = 0
  · simp [e]
  rw [h i j e]

theorem Shift.gauge_fixed (h : Shift v A 0) : gauge v A = A := by
  rw [h.gauge_eq, Real.exp_zero, one_smul]

theorem gauge_exp (v : ι → ℝ) (A : Matrix ι ι ℝ) : exp (gauge v A) = gauge v (exp A) :=
  Matrix.exp_units_conj (gaugeUnit v) A

theorem gauge_mul (v : ι → ℝ) (A B : Matrix ι ι ℝ) : gauge v (A*B) = gauge v A * gauge v B := by
  simp only [gauge,mul_assoc]
  rw [← mul_assoc (gaugeUnit v).inv, (gaugeUnit v).inv_val, one_mul]

theorem gauge_trace (v : ι → ℝ) (A : Matrix ι ι ℝ) : (gauge v A).trace = A.trace := by
  simp only [trace, diag_apply, gauge_apply, sub_self, Real.exp_zero, one_mul]

theorem gauge_sum {α : Type} (v : ι → ℝ) (S : Finset α) (T : α → Matrix ι ι ℝ) :
    gauge v (∑ a ∈ S, T a) = ∑ a ∈ S, gauge v (T a) := by
  simp only [gauge, Finset.mul_sum, Finset.sum_mul]

theorem gauge_add (v : ι → ℝ) (A B : Matrix ι ι ℝ) : gauge v (A+B) = gauge v A + gauge v B := by
  simp only [gauge, Matrix.mul_add, Matrix.add_mul]

theorem gauge_sub (v : ι → ℝ) (A B : Matrix ι ι ℝ) : gauge v (A-B) = gauge v A - gauge v B := by
  simp only [gauge, Matrix.mul_sub, Matrix.sub_mul]

theorem gauge_scale (v : ι → ℝ) (r : ℝ) (A : Matrix ι ι ℝ) :
    gauge v (r • A) = r • gauge v A := by simp only [gauge, Matrix.mul_smul, Matrix.smul_mul]

theorem Shift.exp_insert (h : Shift v B q) (A : Matrix ι ι ℝ) :
    (exp A * B).trace = Real.exp q * (exp (gauge v A) * B).trace := by
  rw [← gauge_trace v (exp A * B), gauge_mul, ← gauge_exp, h.gauge_eq, Matrix.mul_smul,
    trace_smul, smul_eq_mul]

end General

variable {X : Type} [Fintype X]

def charge (v : X → ℝ) (a : Bits X) : ℝ := ∑ x, if a x then v x else 0
def potential (v : X → ℝ) (a : Fock X) := charge v a.1 + charge v a.2

theorem charge_flip (v : X → ℝ) (a : Bits X) (x : X) (h : a x = false) :
    charge v (flip x a) = v x + charge v a := by
  unfold charge
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ (fun z => if a z then v z else 0)
    (mem_univ x), flip_at, h]
  simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, zero_add]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [flip_off _ (mem_erase.mp hz).1]

theorem shift_f (v : X → ℝ) (x : X) : Shift (charge v) (f x) (-v x) := by
  intro a d he
  simp only [f, of_apply] at he
  split at he
  · rename_i h
    rw [← h.2, charge_flip v a x h.1]
    ring
  contradiction

theorem shift_c (v : X → ℝ) (s : Bool) (x : X) : Shift (potential v) (c s x) (-v x) := by
  cases s
  · exact (add_zero (-v x)) ▸ ((shift_f v x).tensor (shift_one (charge v)))
  · exact (zero_add (-v x)) ▸ ((shift_diag (charge v) (fun a => ∏ i, sign (a i))).tensor (shift_f v x))

theorem shift_hop (v : X → ℝ) (s : Bool) (x y : X) :
    Shift (potential v) (hop s x y) (v x-v y) := by
  rw [hop, sub_eq_add_neg]
  simpa only [neg_neg] using (shift_c v s x).transpose.mul (shift_c v s y)

theorem shift_num (v : X → ℝ) (s : Bool) (x : X) : Shift (potential v) (num s x) 0 := by
  change Shift _ (hop s x x) _
  simpa only [sub_self] using shift_hop v s x x

theorem shift_pair (v : X → ℝ) (x y : X) :
    Shift (potential v) (pair x y) (2*(v x-v y)) := by
  have h := (shift_f v x).transpose.mul (shift_f v y)
  rw [pair_tensor, two_mul, sub_eq_add_neg]
  simpa only [neg_neg, transfer] using! h.tensor h

theorem gauge_N (v : X → ℝ) : gauge (potential v) (N X) = N X := by
  simp only [N, gauge_sum, gauge_add, (shift_num v _ _).gauge_fixed]

theorem gauge_double (v : X → ℝ) : gauge (potential v) (double X) = double X := by
  simp only [double, gauge_sum, gauge_mul, (shift_num v _ _).gauge_fixed]

end AH
