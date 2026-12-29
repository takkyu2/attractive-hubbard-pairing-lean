module

public import Pairing.PairRemoval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Occupation control of a diffuse family of endpoints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Supply
open GibbsTrace

variable {X I : Type} [Fintype X] {k : ℕ}


def law (p : Fin k → X → ℝ) (x : Fin k → X) := ∏ i, p i (x i)

variable {p : Fin k → X → ℝ}

omit [Fintype X] in
theorem law_nn (hp : ∀ i x, 0 ≤ p i x) (x : Fin k → X) :
    0 ≤ law p x := prod_nonneg (fun _ _ => hp ..)

theorem law_sub (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1) :
    ∑ x, law p x ≤ 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hp ..) (fun _ _ => hm _)

def weight (p : Fin k → X → ℝ) (a : Fock X) := ∑ x, law p x * occupancy x a

theorem second_source (p : Fin k → X → ℝ) :
    secondOp (law p) source = diagonal (weight p) := by
  ext a b
  simp only [secondOp,meanOp,source_square,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,diagonal_apply]
  by_cases h : a = b <;> simp only [h,↓reduceIte,mul_zero,sum_const_zero,weight]

theorem weight_le (hp : ∀ i x, 0 ≤ p i x) (a : Fock X) :
    0 ≤ weight p a ∧ weight p a ≤ ∏ i, ∑ x, p i x * bit a.1 x := by
  rw [weight,Fintype.prod_sum]
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (law_nn hp x) (occupancy_le x a).1
  apply sum_le_sum
  intro x _
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (occupancy_le x a).2 (law_nn hp x)

def hits (p : Fin k → X → ℝ) (a : Fock X) := ∑ i, ∑ x, p i x * bit a.1 x

theorem weight_exp (hp : ∀ i x, 0 ≤ p i x) {r : ℝ} (hr : 0 < r) (a : Fock X) :
    weight p a ≤ r^k * Real.exp (hits p a/r - k) := by
  let v (i : Fin k) := ∑ x, p i x * bit a.1 x
  have h1 (i : Fin k) : v i ≤ r * Real.exp (v i/r - 1) := by
    rw [mul_comm,← div_le_iff₀ hr]
    simpa only [sub_add_cancel] using Real.add_one_le_exp (v i/r-1)
  apply (weight_le hp a).2.trans
  apply (prod_le_prod₀ (fun i _ => sum_nonneg fun x _ =>
    mul_nonneg (hp i x) (bit_nn _ _)) (fun i _ => h1 i)).trans_eq
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,sum_sub_distrib,← Finset.sum_div,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

end AH.Supply
