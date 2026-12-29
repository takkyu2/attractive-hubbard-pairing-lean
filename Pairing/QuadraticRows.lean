module

public import Pairing.SafeRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Schur test that permits a different comparison vector on every time edge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Wire

variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ} {p q : ℝ} {h : ι → ℝ}

def Squares (p : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ y : ι → ℝ, ∑ i, (A *ᵥ y) i ^ 2 ≤ p^2 * ∑ i, y i ^ 2

theorem Squares.mul (ha : Squares p A) (hb : Squares q B) : Squares (p*q) (A*B) := by
  intro y
  rw [← mulVec_mulVec,mul_pow,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb y) (sq_nonneg _))

theorem young {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    2*x*y ≤ t/s*x^2 + s/t*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (s*y-t*x)]

theorem RowTest.bilinear (ha : RowTest h p A) (hs : A.IsSymm) (hh : ∀ i, 0 < h i)
    (x y : ι → ℝ) :
    ∑ i, 2*x i * (A *ᵥ y) i ≤ p * (∑ i, x i ^ 2) + p * ∑ i, y i ^ 2 := by
  have hd (v : ι → ℝ) : ∑ i, ∑ j, A i j * (h j / h i * v i ^ 2) ≤ p * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    simp only [← mul_assoc,← Finset.sum_mul,div_eq_mul_inv]
    rw [← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hh i)).mpr (ha.2.2 i)) (sq_nonneg _)
  apply le_trans _ (add_le_add (hd x) (hd y))
  rw [sum_comm (f := fun i j => A i j * (h j / h i * y i ^ 2)),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mulVec,dotProduct,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have he : A j i = A i j := congrArg (fun T : Matrix ι ι ℝ => T i j) hs.eq
  rw [he,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (young (hh _) (hh _) _ _) (ha.2.1 i j)

theorem RowTest.squares (ha : RowTest h p A) (hs : A.IsSymm) (hh : ∀ i, 0 < h i) (hp : 0 < p) :
    Squares p A := by
  intro y
  have he := ha.bilinear hs hh (A *ᵥ y) (p • y)
  simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow] at he
  have hf (u : ℝ) : 2*u*(p*u) = (2*p)*u^2 := by ring
  simp only [hf,← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

variable [DecidableEq ι]

theorem Squares.trace (ha : Squares p A) (hp : 0 ≤ p) : A.trace ≤ Fintype.card ι * p := by
  rw [Matrix.trace,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have he := ha (fun j => if j = i then 1 else 0)
  simp [mulVec,dotProduct] at he
  exact le_of_sq_le_sq ((single_le_sum (fun j _ => sq_nonneg (A j i)) (mem_univ i)).trans he) hp

theorem Squares.list {k : ℕ} (T : Fin k → Matrix ι ι ℝ) (r : Fin k → ℝ)
    (h : ∀ i, Squares (r i) (T i)) :
    Squares (∏ i, r i) (List.ofFn T).prod := by
  induction k with
  | zero => simp [Squares]
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact (h 0).mul (ih _ _ fun i => h i.succ)

theorem squares_circle {n : ℕ} (T : Coord n → Matrix ι ι ℝ) (r : Coord n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, Squares (r i) (T i)) :
    (∑ z : Coord n → ι, ∏ i, T i (z (i-1)) (z i)) ≤ Fintype.card ι * ∏ i, r i := by
  rw [← cycle_trace,← Equiv.prod_comp (zIndex n) r]
  exact (Squares.list _ _ (fun i => h (zIndex n i))).trace (prod_nonneg fun _ _ => hr _)

end AH.Census
