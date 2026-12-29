module

public import Pairing.CubeFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging an exponential moment to conditional first moments including the present -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

def ledger (a : ℝ) (f : ℕ → Ω → ℝ) (s : ℕ) (o : Ω) :=
  Real.exp (a * ∑ j ∈ range s, f j o)

def gain (a : ℝ) (f : ℕ → Ω → ℝ) (s : ℕ) (o : Ω) :=
  ledger a f (s+1) o - if s = 0 then 0 else ledger a f s o

theorem gain_total (f : ℕ → Ω → ℝ) (a : ℝ) (t : ℕ) (o : Ω) :
    ∑ s ∈ range (t+1), gain a f s o = ledger a f (t+1) o := by
  induction t with
  | zero => simp [gain]
  | succ t ih => rw [sum_range_succ,ih,gain,ite_eq_right (Nat.succ_ne_zero _)]; ring

theorem gain_nonneg (ha : 0 ≤ a) (hf : ∀ s ≤ m, ∀ o, 0 ≤ f s o) (hs : s ≤ m)
    (o : Ω) : 0 ≤ gain a f s o := by
  rw [gain,sub_nonneg]
  split
  · exact (Real.exp_pos _).le
  unfold ledger
  rw [sum_range_succ]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf s hs o)) ha)

theorem due (f : ℕ → Ω → ℝ) (a : ℝ) (s : ℕ) (o : Ω) :
    ledger a f (s+1) o - ledger a f s o ≤ a * (ledger a f (s+1) o * f s o) := by
  have he : ledger a f (s+1) o * Real.exp (-(a*f s o)) = ledger a f s o := by
    unfold ledger
    rw [← Real.exp_add,sum_range_succ]
    congr 1; ring
  have hp : 0 < ledger a f (s+1) o := Real.exp_pos _
  linarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (a*f s o)) hp.le]

theorem expand (f : ℕ → Ω → ℝ) (a : ℝ) (m : ℕ) (o : Ω) :
    ledger a f (m+1) o ≤ 1 +
      a * ∑ s ∈ range (m+1), ∑ j ∈ range (m+1-s), gain a f s o * f (s+j) o := by
  rw [← sum_range_diag_flip (m+1) (fun s j => gain a f s o * f (s+j) o),← sub_le_iff_le_add']
  have h₀ : ledger a f 0 o = 1 := by simp [ledger]
  rw [← h₀,← sum_range_sub (fun t => ledger a f t o),mul_sum]
  refine sum_le_sum fun t _ => (due f a t o).trans_eq ?_
  rw [← gain_total,sum_mul]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

end AH.Cubic.RayPath
