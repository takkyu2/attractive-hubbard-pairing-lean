module

public import Pairing.SheetLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Paying for every initial winding sector at once -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

theorem stake_nn (G : Dial (Bond n)) (T : Trial w bgt) (r : Ledger n) :
    0 ≤ stake G T r := mul_nonneg (prize_nn ..) (reward_pos _).le

theorem stake_le (G : Dial (Bond n)) (T : Trial w bgt) (r : Ledger n) :
    stake G T r ≤ 2 := by
  refine (mul_le_of_le_one_left (reward_pos _).le ((prize_le ..).trans (gain_range ..).2)).trans ?_
  have := T.pos
  exact mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr soft_pos.le)
      (by positivity)))

theorem Ready.staked (hr : Ready G γ) (T : Trial w bgt) (A₀ : Field n → Prop) :
    Weight (fun r => portion G A₀ r * stake G T r) :=
  (hr.mass_part A₀).test (b := 2) (stake_nn G T) (stake_le G T)

theorem turn_pay (hr : Ready G γ) (D : Site n → ℝ) (d : Bool) (b : ℝ) :
    (∑' r, portion G (atDemand D) r * stake G (around n d) r) ≤
      4*∑' r, portion G (missCut D d b) r := by
  let T := around n d
  have he (r : Ledger n) :
      portion G (atDemand D) r * stake G T r ≤
        portion G (matchCut D d b) r * stake G T r + 2*portion G (missCut D d b) r := by
    by_cases ht : crossings n (value r) d = b
    · by_cases hd : demand (value r) = D <;> simp [portion,atDemand,matchCut,missCut,ht,bit,hd]
    have hs := mul_le_mul_of_nonneg_left (stake_le G T r) ((hr.mass_part (atDemand D)).nn r)
    by_cases hd : demand (value r) = D
    · simpa [portion,atDemand,matchCut,missCut,ht,bit,hd,mul_comm (2:ℝ)] using hs
    simp [portion,atDemand,matchCut,missCut,bit,hd]
  have h₁ := (hr.staked T (matchCut D d b)).sum
  have h₂ := (hr.mass_part (missCut D d b)).sum.mul_left 2
  refine ((hr.staked T (atDemand D)).sum.tsum_le_tsum he (h₁.add h₂)).trans ?_
  rw [h₁.tsum_add h₂,tsum_mul_left]
  unfold T
  linarith [cut_pay hr D d b]

end AH.Park
