module

public import Pairing.RiskBranch
public import Pairing.RiskQueues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pricing a single request with its alternative stopping decision -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

theorem node (hs : Scheme μ D) (W : Mean (Sample n Ω)) (U : Sample n Ω → ℝ) (x : Site n)
    {v : ℝ} (hv : 0 ≤ v) (hu : ∀ p, 0 ≤ U p)
    (h₁ : W (fun p => alive D p (j,x) * U p) ≤ baseFee j*v)
    (h₂ : ∀ y ∈ ringSites j x, W (fun p => alive D p (lag j,x) * (alive D p (lag j,y) * U p)) ≤
      baseFee (lag j) * (baseFee (lag j) * v))
    (h₃ : W (fun p => bit (D.alarm p.1 (j+1,x)) * U p) ≤ fine (j+1)*v) :
    W (fun p => bit (D.clear p.1 (j+1,x)) * ticket j p.2 (j+1,x) * U p) ≤ baseFee (j+1)*v := by
  refine (W.mono (g := fun p => branch D j p x * U p)
    (fun p => mul_le_mul_of_nonneg_right (branch_le hs p j x) (hu p))).trans ?_
  simp only [branch,add_mul,sum_mul,mul_assoc,Mean.add,Mean.scale]
  have hd := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (ringSites j x).card)
  rw [W.total (fun y p => alive D p (lag j,x) * (alive D p (lag j,y)*U p))]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ rare_pos.le)
    (sum_le_sum h₂)) (add_le_add (mul_le_mul_of_nonneg_left h₃ rare_pos.le) hd)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (budget (ring_size j x)) hv)

end AH.Risk
