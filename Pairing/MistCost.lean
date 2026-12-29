module

public import Pairing.RiskGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Polynomial witness tails on dyadic radii and finite bounds for their sums -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def tax (β i : ℕ) := ((2:ℝ)^(β*(i+1)))⁻¹

theorem tax_pos (β i : ℕ) : 0 < tax β i := by unfold tax; positivity

theorem tax_anti (β : ℕ) : Antitone (tax β) := by
  intro i j hij
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_two_bound (Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)))

theorem tax_sum (β δ i : ℕ) : tax (β+δ) i = tax β i * tax δ i := by
  rw [tax,tax,tax,add_mul,pow_add,mul_inv]

theorem tax_up (β i : ℕ) : 2^β * tax β (i+1) = tax β i := by
  rw [tax,tax,Nat.mul_succ,pow_add,mul_inv]
  have hp : (2:ℝ)^β ≠ 0 := by positivity
  field_simp

theorem tax_tail (hβ : 1 ≤ β) (i k : ℕ) :
    ∑ j ∈ Ico i k, tax β j ≤ 2*tax β i := by
  by_cases h : i < k
  · have he : Ico i k = insert i (Ico (i+1) k) := by
      ext; simp only [mem_insert,mem_Ico]; omega
    rw [he,sum_insert (by simp)]
    have hs := tax_tail hβ (i+1) k
    have he : 2*tax β (i+1) ≤ tax β i := by
      refine le_trans ?_ (tax_up β i).le
      exact mul_le_mul_of_nonneg_right
        ((pow_one (2:ℝ)).symm.le.trans (pow_two_bound hβ)) (tax_pos ..).le
    linarith
  rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty]
  exact mul_nonneg (by norm_num) (tax_pos ..).le
termination_by k-i

theorem twoinv {a b d : ℕ} (h : a+d ≤ b) :
    (2:ℝ)^a * (2^b)⁻¹ ≤ (2^d)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_two_bound h

theorem tax_tiny (j : ℕ) : ((2:ℝ)^(48+26*j)) * (2*tax 1000 j) ≤ fine j := by
  rw [← mul_assoc,← pow_succ]
  exact twoinv (by omega)

theorem fine_le (j : ℕ) : fine j ≤ baseFee j := by
  rw [fine,baseFee,price,div_eq_mul_inv,← mul_inv,
    show (4:ℝ) = 2^2 by norm_num,← pow_add]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_two_bound (by omega))

end AH.Risk
