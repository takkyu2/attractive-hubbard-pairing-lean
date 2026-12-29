module

public import Pairing.SheetTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nonzero winding relative to any prescribed reference value -/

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

def matchCut (D : Site n → ℝ) (d : Bool) (b : ℝ) (u : Field n) :=
  demand u = D ∧ crossings n u d = b

def missCut (D : Site n → ℝ) (d : Bool) (b : ℝ) (u : Field n) :=
  demand u = D ∧ crossings n u d ≠ b

theorem period_smul (d : Bool) (a : ℝ) (w : Stream n) :
    periodSum n d (a • w) = a * periodSum n d w := by
  have he : directed d (a • w) = a • directed d w := by cases d <;> rfl
  rw [periodSum,he,map_smul]
  rfl

theorem loop_cut {b : ℝ} {D : Site n → ℝ} (hk : k ≠ 0) (hu : matchCut D d b u)
    (f : Surface n) (he : realFlow v = realFlow u + via (loop n d) k f) :
    missCut D d b v := by
  refine ⟨?_,?_⟩
  · funext y
    rw [demand_at,he,map_add,via_source,loop_closed,mul_zero,add_zero,← demand_at,hu.1]
  change periodSum n d (realFlow v) ≠ b
  rw [he,periodSum_add,via,periodSum_add,periodSum_rot,add_zero,period_smul,loop_unit,mul_one,
    show periodSum n d (realFlow u) = b from hu.2]
  simpa using hk

def loopTest (D : Site n → ℝ) (d : Bool) (b : ℝ) :
    Test (loop n d) (matchCut D d b) (missCut D d b) (missCut D d b) where
  W w := periodSum n d w - b
  rot f w := by simp [periodSum_add,periodSum_rot]
  one w := by simp only [periodSum_add,loop_unit]; ring
  origin _ hu := sub_eq_zero.mpr hu.2
  plus _ _ hu := loop_cut (by decide) hu
  minus _ _ hu := loop_cut (by decide) hu

theorem cut_pay (hr : Ready G γ) (D : Site n → ℝ) (d : Bool) (b : ℝ) :
    (∑' r, portion G (matchCut D d b) r * stake G (around n d) r) ≤
      2*∑' r, portion G (missCut D d b) r := by
  rw [two_mul]
  exact eval_pay (around n d) (loopTest D d b) hr (loop_integer n d) (loop_bound n d)

end AH.Park
