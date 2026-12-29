module

public import Pairing.LabelContract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Alternating sums over labels, votes and assignments with fixed status -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray

variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

def raw (K : I → Y → Option Bool → ℝ) (w : I → Option Bool) (r : I ≃ Y) :=
  ∏ i, K i (r i) (w i)

def total (K : I → Y → Option Bool → ℝ) (w : I → Option Bool) := ∑ r : I ≃ Y, raw K w r

def sector (u v : E → C) (p : Bool → C) (d : Y → C)
    (P : I → Tag Y E C → ℝ) (a : I → Tag Y E C) (s : Option Bool) (f : (E → ℤ) → ℝ) :=
  fee u v p d P a * ∑ t ∈ Route.sector u v (volume a)
    (demand u v p d a - Tie.change p s), Route.amount (volume a) t * f t

theorem sector_eq (h : Opened a w s) (f : (E → ℤ) → ℝ) :
    sector u v p d P a s f =
      ∑ r : I ≃ Y, ∑ b : I → Bool, mass u v p d P w r a b * f (flow a b) := by
  rw [sector,← law u v p d P h,sum_comm]

omit [Fintype Y] [Fintype E] [Fintype C] in
theorem independent {L : Type} [Fintype L] (F : I → L → Bool → ℝ) :
    (∑ a : I → L, ∑ b : I → Bool, ∏ i, F i (a i) (b i)) =
      ∏ i, ∑ l, ∑ b, F i l b := by
  simp only [Fintype.prod_sum]

namespace Contract
variable (h : Contract u v p d K P G η)
include h

omit [Fintype I] in
theorem row_nn (i : I) (y : Y) (s : Option Bool) : 0 ≤ rowTotal u v p d P i y s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => stake_nn _ _ _ _ P h.pos ..

theorem dominates (w : I → Option Bool) (r : I ≃ Y) :
    (∑ a : I → Tag Y E C, ∑ b : I → Bool, mass u v p d P w r a b) ≤ raw K w r := by
  unfold mass
  rw [independent (fun i => stake u v p d P i (r i) (w i))]
  exact prod_le_prod₀ (fun _ _ => h.row_nn ..) fun _ _ => h.bound ..

theorem retains (r : I ≃ Y) :
    (∑ a : I → Tag Y E C, ∑ b : I → Bool, mass u v p d P (shut I) r a b) = raw K (shut I) r := by
  unfold mass
  rw [independent (fun i => stake u v p d P i (r i) (shut I i))]
  exact prod_congr rfl fun _ _ => h.closed ..

theorem norm :
    (∑ a : I → Tag Y E C, sector u v p d P a none (fun _ => 1)) = total K (shut I) := by
  have he (a : I → Tag Y E C) : Opened a (shut I) none := rfl
  simp only [fun a => sector_eq (u := u) (v := v) (p := p) (d := d) (P := P) (he a),mul_one]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => h.retains r

end Contract
end AH.Label
