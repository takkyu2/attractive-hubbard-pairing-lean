module

public import Pairing.LabelOffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact division of closed weights and a dominated portion of each opening -/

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

def rowTotal (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (i : I) (y : Y) (s : Option Bool) := ∑ l, ∑ b, stake u v p d P i y s l b

namespace Terms
variable (h : Terms u v p d K G D α η)
local notation "𝓟₀" => quote u v p d K G α

include h

omit [Fintype I] [Fintype Y] in
theorem nn (i : I) (l : Tag Y E C) : 0 ≤ 𝓟₀ i l := by
  rcases l with y|l
  · rw [quote]
    exact div_nonneg (sub_nonneg.mpr (h.credit i y)) (by norm_num)
  exact mul_nonneg h.cost (bit_nn _)

omit h [Fintype I] in
theorem closed (u v : E → C) (p : Bool → C) (d : Y → C) (K : I → Y → Option Bool → ℝ)
    (G : I → C → Prop) (α : ℝ) (i : I) (y : Y) :
    rowTotal u v p d (quote u v p d K G α) i y none = K i y none := by
  have he (l : Offer E C) (b : Bool) :
      stake u v p d (quote u v p d K G α) i y none (.inr l) b =
      α * bit (eligible u v p G i l ∧ wants u v p b l = d y) := by
    rw [stake,quote,mul_assoc,← bit_and]
    rcases l with _|(_|_) <;> simp [allowed,accepts,ask,wants,Tie.exit]
  rw [rowTotal,Fintype.sum_sum_type]
  simp only [he]
  have hl (z : Y) : (∑ b, stake u v p d (quote u v p d K G α) i y none (.inl z) b) =
      if z = y then K i z none - rebate u v p G α i (d z) else 0 := by
    simp [stake,quote,bit,allowed,accepts,ask]
    split <;> ring
  simp only [hl,sum_ite_eq',mem_univ,ite_true,rebate,sub_add_cancel]

omit [Fintype I] in
theorem opened (i : I) (y : Y) (z : Bool) :
    rowTotal u v p d 𝓟₀ i y (some z) ≤ K i y (some z) := by
  unfold rowTotal
  rw [sum_eq_single_of_mem (pin z) (mem_univ _)]
  · have he (b : Bool) : stake u v p d 𝓟₀ i y (some z) (pin z) b =
        α * bit (G i (p z) ∧ p (!z) = d y) := by
      simp only [stake,pin,quote,eligible,mul_assoc,← bit_and]
      simp [allowed,pin,ask,Tie.exit,accepts]
    rw [Fintype.sum_bool,he,he]
    by_cases hs : G i (p z) ∧ p (!z) = d y
    · rw [bit_true hs,mul_one,← two_mul]; exact h.source i y z hs.1 hs.2
    rw [bit_false hs,mul_zero,add_zero]; exact h.nonneg ..
  intro l _ hl
  exact sum_eq_zero fun b _ => by
    rw [stake,bit_false (fun he => hl (he.1 _ rfl)),mul_zero]

end Terms
end AH.Label
