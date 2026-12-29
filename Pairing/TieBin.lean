module

public import Pairing.TieDemand

/-! # Symmetric edge tags give binomial multiplicities with arbitrary capacities -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable (u v : E → C) (p : Bool → C) (n : E → ℕ) (b : Y → C)
local notation "W₅" => Choices n

def flags (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun f := univ.filter fun j => f j
  invFun S := fun j => decide (j ∈ S)
  left_inv f := by funext j; simp
  right_inv S := by ext j; simp

def coeff (k : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then k.choose j.toNat else 0

theorem coeff_eq (k : ℕ) (j : ℤ) :
    (∑ w : Fin k → Bool, if tally w = j then (1:ℝ) else 0) = coeff k j := by
  have he := Equiv.sum_comp (flags k) (fun S => if (S.card:ℤ) = j then (1:ℝ) else 0)
  refine he.trans ?_
  unfold coeff
  split
  · rename_i hj
    have hs : univ.filter (fun S : Finset (Fin k) => (S.card:ℤ) = j) =
        univ.powersetCard j.toNat := by
      ext S
      simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      omega
    rw [← sum_filter,hs,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rename_i hj
  exact sum_eq_zero fun S _ => ite_eq_right (by omega)

omit [Fintype E] in
theorem bound (w : W₅) (e : E) : flow n w e ∈ Set.Icc (0:ℤ) (n e) := by
  have h := card_filter_le (univ : Finset (Fin (n e))) (fun i => w e i)
  rw [card_univ,Fintype.card_fin] at h
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr h⟩

theorem multiplicity (t : E → ℤ) :
    (∑ w : W₅, if flow n w = t then (1:ℝ) else 0) = ∏ e, coeff (n e) (t e) := by
  simp only [← coeff_eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  split
  · rename_i he
    exact (prod_eq_one fun e _ => ite_eq_left (congrFun he e)).symm
  rename_i he
  obtain ⟨e,hh⟩ := Function.ne_iff.mp he
  symm
  apply prod_eq_zero (mem_univ e)
  exact ite_eq_right hh

end AH.Tie
