module

public import Pairing.TiePartition
public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The conditional defect lottery as a normalized finite mean -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray

variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Dial

def weight (t : E → ℤ) := ∏ e, coeff (G.n e) (t e)
def tailSet (t : E → ℤ) := univ.filter (fun e => ¬G.central e (t e))
def funds (t : E → ℤ) (f : Finset E → ℝ) := ∑ T, Kit.sliceMass G t T * f T

theorem weight_pos (ht : t ∈ base G.n) : 0 < G.weight t :=
  prod_pos fun e _ => (coeff_pos ..).mpr ((within G.n t).mp ht e)

theorem slices_nn (t : E → ℤ) (T : Finset E) : 0 ≤ Kit.sliceMass G t T :=
  mul_nonneg (prod_nonneg fun _ _ => G.defect_nn ..)
    (prod_nonneg fun _ _ => sum_nonneg fun _ _ => slice_nn ..)

def draw {t : E → ℤ} (ht : t ∈ base G.n) : Mean (Finset E) where
  apply f := G.funds t f / G.weight t
  const a := by
    rw [funds,← sum_mul,Kit.sum_slices,← weight,mul_div_cancel_left₀ _ (G.weight_pos ht).ne']
  add f g := by simp only [funds,mul_add,sum_add_distrib,add_div]
  scale a f := by simp only [funds,mul_left_comm _ a,← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right
    (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T) (G.slices_nn t T)) (G.weight_pos ht).le

def pool (t : E → ℤ) : Mean (Finset E) :=
  if ht : t ∈ base G.n then G.draw ht else atom ∅

theorem pay_pool (ht : t ∈ base G.n) (f : Finset E → ℝ) :
    G.weight t * G.pool t f = G.funds t f := by
  rw [pool,dite_eq_left ht]
  exact mul_div_cancel₀ _ (G.weight_pos ht).ne'

theorem subset_bit (S T : Finset E) :
    bit (S ⊆ T) = ∏ e ∈ Tᶜ, bit (e ∉ S) := by
  by_cases h : S ⊆ T
  · rw [bit_true h]
    exact (prod_eq_one fun e he => bit_true (fun hs => mem_compl.mp he (h hs))).symm
  obtain ⟨e,he,hn⟩ := not_subset.mp h
  rw [bit_false h, prod_eq_zero (mem_compl.mpr hn) (bit_false (not_not.mpr he))]

theorem required_funds (t : E → ℤ) (S : Finset E) :
    G.funds t (fun T => bit (S ⊆ T)) =
    ∏ e, (G.defect e (t e) + G.openMass e (t e)*bit (e ∉ S)) := by
  rw [← Tensor.expand]
  exact sum_congr rfl fun T _ => by
    simp only [subset_bit,Kit.sliceMass,Tensor.isDefect,prod_mul_distrib,mul_assoc]

end Dial
end AH.Tie
