module

public import Pairing.CycleTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row test for a time-dependent nonnegative path sum on a circle -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Wire

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n : ℕ}
  {h : ι → ℝ} {p q : ℝ} {A B : Matrix ι ι ℝ}

def RowTest (h : ι → ℝ) (p : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  0 ≤ p ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j * h j ≤ p * h i

omit [DecidableEq ι] in
theorem RowTest.mul (ha : RowTest h p A) (hb : RowTest h q B) : RowTest h (p*q) (A*B) := by
  refine ⟨mul_nonneg ha.1 hb.1,fun i j => sum_nonneg fun k _ =>
    mul_nonneg (ha.2.1 i k) (hb.2.1 k j),?_⟩
  intro i
  simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  apply le_trans (b := ∑ k, A i k * (q*h k))
  · apply sum_le_sum
    intro k _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.2.2 k) (ha.2.1 i k)
  simp_rw [mul_left_comm (A i _) q]
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ha.2.2 i) hb.1

theorem RowTest.list {k : ℕ} {T : Fin k → Matrix ι ι ℝ} {r : Fin k → ℝ}
    (ht : ∀ i, RowTest h (r i) (T i)) :
    RowTest h (∏ i, r i) (List.ofFn T).prod := by
  induction k with
  | zero =>
    simp [RowTest,Matrix.one_apply]
    intro i j; split <;> simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact (ht 0).mul (ih fun i => ht i.succ)

omit [DecidableEq ι] in
theorem RowTest.trace (ha : RowTest h p A) (hh : ∀ i, 0 < h i) :
    A.trace ≤ Fintype.card ι * p := by
  rw [Matrix.trace,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => le_of_mul_le_mul_right
    ((single_le_sum (fun j _ => mul_nonneg (ha.2.1 i j) (hh j).le) (mem_univ i)).trans
      (ha.2.2 i)) (hh i)

theorem path_test (d : Coord n → ι → ι → α → ℝ) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (r : Coord n → ℝ) (hr : ∀ k, 0 ≤ r k) (hd : ∀ k i j a, 0 ≤ d k i j a)
    (hu : ∀ k i, ∑ j, (∑ a, d k i j a) * v j ≤ r k * v i) :
    (∑ z : Coord n → ι, ∑ R : Coord n → α,
      ∏ k, d k (z (k-1)) (z k) (R k)) ≤ Fintype.card ι * ∏ k, r k := by
  let T (k : Coord n) : Matrix ι ι ℝ := Matrix.of (fun i j => ∑ a, d k i j a)
  have ht (k : Coord n) : RowTest v (r k) (T k) :=
    ⟨hr k,fun i j => sum_nonneg (fun a _ => hd k i j a),hu k⟩
  have he := (RowTest.list (fun i : Fin (side n) => ht (zIndex n i))).trace hv
  rw [Equiv.prod_comp (zIndex n) r] at he
  change (cycleProd T).trace ≤ _ at he
  simpa only [cycle_trace,T,of_apply,Fintype.prod_sum] using! he

end AH.Census
