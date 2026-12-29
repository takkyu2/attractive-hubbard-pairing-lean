module

public import Pairing.LabelProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dominating open sums by the actual broken rows without a multiplicity penalty -/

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

def broken (K : I → Y → Option Bool → ℝ) (z : Bool) := ∑ i, total K (cut i z)

def trials (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (w : I → Option Bool) (r : I ≃ Y) (f : (I → Tag Y E C) → (E → ℤ) → ℝ) :=
  ∑ a : I → Tag Y E C, ∑ b : I → Bool, mass u v p d P w r a b * f a (flow a b)

theorem collapse (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (f : (I → Tag Y E C) → (E → ℤ) → ℝ) :
    (∑ a, sector u v p d P a none (f a)) =
      ∑ r, trials u v p d P (shut I) r f := by
  have he (a : I → Tag Y E C) : Opened a (shut I) none := rfl
  simp only [fun a => sector_eq (u := u) (v := v) (p := p) (d := d) (P := P) (he a)]
  rw [sum_comm]; rfl

namespace Contract
variable (h : Contract u v p d K P G η)
include h

theorem nn (a : I → Tag Y E C) (s : Option Bool) {f : (E → ℤ) → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ sector u v p d P a s f :=
  mul_nonneg (fee_nn _ _ _ _ P h.pos a)
    (sum_nonneg fun _ _ => mul_nonneg (Route.amount_nn ..) (hf _))

theorem open_le (z : Bool) (f : (I → Tag Y E C) → (E → ℤ) → ℝ)
    (hf : ∀ a t, 0 ≤ f a t) (hh : ∀ a, ¬hasPins a → ∀ t, f a t = 0) :
    (∑ a, sector u v p d P a (some z) (f a)) ≤
      ∑ i, ∑ r, trials u v p d P (cut i z) r f := by
  unfold trials
  simp only [sum_comm (s := (univ : Finset (I ≃ Y))) (t := (univ : Finset (I → Tag Y E C)))]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun a _ => ?_
  have hn (i : I) (_ : i ∈ univ) :
      0 ≤ ∑ r : I ≃ Y, ∑ b : I → Bool,
        mass u v p d P (cut i z) r a b * f a (flow a b) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mass_nn _ _ _ _ P h.pos ..) (hf ..)
  by_cases ha : hasPins a
  · obtain ⟨i,hi⟩ := ha z
    rw [sector_eq (w := cut i z) (show Opened a (cut i z) (some z) from ⟨i,hi,rfl⟩)]
    exact single_le_sum hn (mem_univ i)
  refine le_trans ?_ (sum_nonneg hn)
  simp [sector,hh _ ha]

theorem opened (z : Bool) :
    (∑ a, sector u v p d P a (some z) (fun _ => bit (hasPins a))) ≤ broken K z := by
  refine (h.open_le z (fun a _ => bit (hasPins a)) (fun _ _ => bit_nn _)
    (fun _ he _ => bit_false he)).trans ?_
  refine sum_le_sum fun i _ => sum_le_sum fun r _ => le_trans ?_ (h.dominates (cut i z) r)
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_of_le_one_right (mass_nn _ _ _ _ P h.pos ..) (bit_le _)

end Contract
end AH.Label
