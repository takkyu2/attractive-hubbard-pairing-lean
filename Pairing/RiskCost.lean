module

public import Pairing.RiskZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected charge and completion cost from the single-point survival bound -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {A : Law n} {P : Stream n} {B : ℝ} {w : Site n → ℝ}

theorem sum_risk (ha : Survival A) (j : ℕ) (hw : ∀ x, 0 ≤ w x) :
    walk (expanded A) j (fun H => ∑ c ∈ H j, w c) ≤ price j * ∑ c, w c := by
  let E := walk (expanded A) j
  have e (X : Finset (Site n)) : ∑ c ∈ X, w c = ∑ c, bit (c ∈ X) * w c := by
    simp [bit,ite_mul]
  conv_lhs => arg 2; ext H; rw [e]
  rw [E.total (fun c H => bit (c ∈ H j)*w c),mul_sum]
  exact sum_le_sum fun c _ => by
    rw [E.scale_right]
    exact mul_le_mul_of_nonneg_right (ha j c) (hw c)

theorem average_charge (T : Trial P B) (ha : Survival A) (j : ℕ) :
    walk (expanded A) j (fun H => charge T.weight j (H j) / B) ≤ overhead j := by
  let E := walk (expanded A) j
  have h₁ := area_one j
  have h₂ := growth_one j
  have h₃ := price_pos j
  simp only [div_eq_mul_inv]
  rw [E.scale_right,← div_eq_mul_inv,div_le_iff₀ T.pos]
  refine (sum_risk ha j (w:=fun c => 2*area j*(growth j*localSum T.weight j c))
    (fun c => mul_nonneg (by positivity) (mul_nonneg (by positivity) (local_nn T.w_nn _ _)))).trans ?_
  rw [← mul_sum,← mul_sum]
  have hh := (local_total T.w_nn j).trans (mul_le_mul_of_nonneg_left T.mass (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overhead_bound j) T.pos.le)
  calc
    _ ≤ price j * (2*area j*(growth j*(area j * (3*B)))) := by gcongr
    _ = _ := by ring

theorem risk_left (ha : Survival A) (j : ℕ) :
    1 - A (success j) ≤ (Fintype.card (Site n):ℝ)*price j := by
  let E := walk (expanded A) j
  have hh : E (fun H => bit (H j = ∅)) = A (success j) := by
    have hc := walk_completion (expanded A) j 0
    rw [zero_add,walk_zero] at hc
    exact hc
  have ht := ha j
  have hg := E.mono (f := fun H => 1 - bit (H j = ∅))
    (g := fun H => ∑ x : Site n, bit (x ∈ H j)) (fun H => empty_deficit _)
  rw [E.sub,E.const,hh,E.total (fun x H => bit (x ∈ H j))] at hg
  exact hg.trans ((sum_le_sum (fun x _ => ht x)).trans_eq (by simp))

end AH.Risk
