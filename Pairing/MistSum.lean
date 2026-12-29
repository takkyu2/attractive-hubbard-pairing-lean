module

public import Pairing.MistDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the distance penalty uniformly around the periodic lattice -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

theorem damp_total (i : ℕ) (x : Site n) :
    ∑ y, damping i (dist x y) ≤ 64*(width i:ℝ)^2 := by
  let K := QXY.side n + 1
  let f (l : ℕ) (y : Site n) := if y ∈ disk x ((l+1)*width i) then ((2:ℝ)^(4*l))⁻¹ else 0
  have he (y : Site n) : damping i (dist x y) ≤ ∑ l ∈ range K, f l y := by
    let j := dist x y / width i
    have hj : j ∈ range K :=
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (Park.side_bound x y)))
    have ht : y ∈ disk x ((j+1)*width i) := by
      rw [mem_disk,add_mul,one_mul,mul_comm j]
      have ha := Nat.mod_add_div (dist x y) (width i)
      have hb := Nat.mod_lt (dist x y) (width_pos i)
      unfold j
      omega
    exact (show damping i (dist x y) = f j y from (ite_eq_left ht).symm).le.trans
      (single_le_sum (f := fun l => f l y) (fun l _ => by unfold f; split <;> positivity) hj)
  have hh (l : ℕ) : ∑ y, f l y ≤ 18*(width i:ℝ)^2*tax 1 l := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact shell_bound i l x
  refine (sum_le_sum (fun y _ => he y)).trans ?_
  rw [sum_comm]
  apply (sum_le_sum (fun l _ => hh l)).trans
  rw [← mul_sum]
  have hk := tax_tail (β := 1) (by decide) 0 K
  rw [show Ico 0 K = range K by ext; simp] at hk
  have hl : ∑ j ∈ range K, tax 1 j ≤ 1 := hk.trans_eq (by norm_num [tax])
  exact (mul_le_of_le_one_right (by positivity) hl).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end AH.Risk
