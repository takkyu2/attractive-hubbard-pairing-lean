module

public import Pairing.RiskModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Conditional histories keeping the original sample and its witnesses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

theorem marks_nn (D : MapData n Ω) (o : Ω) (C : List (Request n)) : 0 ≤ marks D o C := by
  induction C with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (bit_nn _) ih

theorem checks_nn (D : MapData n Ω) (o : Ω) (Q : List (Request n)) : 0 ≤ checks D o Q := by
  induction Q with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (bit_nn _) ih

theorem due_nn (D : MapData n Ω) (p : Sample n Ω) (Q : List (Request n)) : 0 ≤ due D p Q := by
  rw [due_eq]
  exact mul_nonneg (checks_nn ..) (req_nn ..)

theorem carry_nn (D : MapData n Ω) (j : ℕ) (p : Sample n Ω) (Q : List (Request n)) :
    0 ≤ carry D j p Q := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [carry_cons]
    exact mul_nonneg (mul_nonneg (bit_nn _) (ticket_nn ..)) ih

def state (μ : Mean Ω) (D : MapData n Ω) (j : ℕ) : Mean (Sample n Ω) :=
  μ.bind fun o => (walk (expanded (atom (D.sites o))) j).map (fun H => (o,H))

theorem state_eq (μ : Mean Ω) (D : MapData n Ω) (j : ℕ) (f : Sample n Ω → ℝ) :
    state μ D j f = μ (fun o => walk (expanded (atom (D.sites o))) j (fun H => f (o,H))) := rfl

theorem state_project (μ : Mean Ω) (D : MapData n Ω) (j : ℕ) (f : History n → ℝ) :
    walk (expanded (μ.map D.sites)) j f = state μ D j (fun p => f p.2) := by
  rw [state_eq]
  induction j generalizing f with
  | zero => simp only [walk_zero]; rfl
  | succ j ih =>
    simp only [walk_next]
    exact ih _

theorem state_raw (μ : Mean Ω) (D : MapData n Ω) (j : ℕ) (f : Ω → ℝ) :
    state μ D j (fun p => f p.1) = μ f := by simp only [state_eq,Mean.const]

theorem advance (μ : Mean Ω) (D : MapData n Ω) (hv : Valid (j+1) Q)
    (C : List (Request n)) :
    state μ D (j+1) (fun p => due D p Q * marks D p.1 C) ≤
      state μ D j (fun p => carry D j p Q * marks D p.1 C) := by
  rw [state_eq,state_eq]
  refine μ.mono fun o => ?_
  rw [walk_next]
  refine walk_support _ _ fun H hn => ?_
  simp only [due_eq,Mean.scale_right,Mean.scale,carry]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (conditional_all hn hv) (checks_nn ..)) (marks_nn ..)

end AH.Risk
