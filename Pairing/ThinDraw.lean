module

public import Pairing.RollOne
public import Pairing.EditionLift
public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent preliminary marks on the sites before path selection -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}

def Allowed (p : ℝ) := 0 ≤ p ∧ p ≤ 1
def weights (I : Type) (p : ℝ) (_ : I) (x : Bool) := if x then p else 1-p

local notation "P₀" => weights I p

omit [Fintype I] in
theorem dice (h : Allowed p) : Roll.Dice (weights I p) where
  nn i x := by cases x; exact sub_nonneg.mpr h.2; exact h.1
  full i := by simp [weights]

def law (I : Type) [Fintype I] (h : Allowed p) : Mean (I → Bool) where
  apply f := Roll.mean (weights I p) f
  const c := by rw [Roll.mean,← sum_mul,(dice (I := I) h).total,one_mul]
  add f g := by simp only [Roll.mean,mul_add,sum_add_distrib]
  scale c f := by
    rw [Roll.mean,Roll.mean,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  mono h' := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h' _) ((dice (I := I) h).nonneg _)

def count (S : Finset I) (x : I → Bool) := ∑ i ∈ S, bit (x i = true)

omit [Fintype I] in
theorem count_eq (S : Finset I) (x : I → Bool) :
    count S x = ((S.filter fun i => x i).card:ℝ) := by
  calc
    _ = ∑ _i ∈ S.filter (fun i => x i), (1:ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : x i = true <;> simp [bit,h]
    _ = _ := by simp

variable (hp : Allowed p)

local notation "L₀" => law I hp

theorem exponential (S : Finset I) (a : ℝ) :
    L₀ (fun x => Real.exp (a * count S x)) = (1-p + p*Real.exp a)^S.card := by
  let w (i : I) (b : Bool) :=
    P₀ i b * (if i ∈ S then Real.exp (a * bit (b = true)) else 1)
  have hh (x : I → Bool) :
      (∏ i, w i (x i)) = Roll.law P₀ x * Real.exp (a * count S x) := by
    simp only [w,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,
      count,mul_sum,Real.exp_sum,Roll.law]
  have he := Fintype.prod_sum (κ := fun _ : I => Bool) w
  simp only [hh] at he
  change Roll.mean P₀ _ = _
  rw [Roll.mean,← he,← prod_subset (subset_univ S) (by
    intro i _ hi
    simp only [w,ite_eq_right hi,mul_one,(dice (I := I) hp).full])]
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  simp [w,weights,bit,hi]
  ring

end AH.Thinning
