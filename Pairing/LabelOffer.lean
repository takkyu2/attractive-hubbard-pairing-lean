module

public import Pairing.LabelCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Offers of symmetric edge and opening labels from local one-particle bounds -/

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

abbrev Offer (E C : Type) := C ⊕ Bool ⊕ E

def eligible (u v : E → C) (p : Bool → C) (G : I → C → Prop) (i : I) :
    Offer E C → Prop
  | .inl x => G i x
  | .inr (.inl z) => G i (p z)
  | .inr (.inr e) => G i (u e) ∨ G i (v e)

def wants (u v : E → C) (p : Bool → C) (b : Bool) : Offer E C → C
  | .inl x => x
  | .inr (.inl z) => p z
  | .inr (.inr e) => endCell u v e b

def rebate (u v : E → C) (p : Bool → C) (G : I → C → Prop) (α : ℝ)
    (i : I) (c : C) :=
  ∑ l : Offer E C, ∑ b : Bool, α * bit (eligible u v p G i l ∧ wants u v p b l = c)

def quote (u v : E → C) (p : Bool → C) (d : Y → C) (K : I → Y → Option Bool → ℝ)
    (G : I → C → Prop) (α : ℝ) (i : I) : Tag Y E C → ℝ
  | .inl y => (K i y none - rebate u v p G α i (d y))/2
  | .inr l => α * bit (eligible u v p G i l)

structure Terms (u v : E → C) (p : Bool → C) (d : Y → C)
    (K : I → Y → Option Bool → ℝ) (G : I → C → Prop) (D : ℕ) (α η : ℝ) : Prop where
  nonneg : ∀ i y s, 0 ≤ K i y s
  cost : 0 ≤ α
  prob : 0 ≤ η
  degree : ∀ b c, (univ.filter fun e => endCell u v e b = c).card ≤ D
  small : ∀ i y, η * K i y none ≤ α
  grant : ∀ i y l b, eligible u v p G i l → wants u v p b l = d y →
    2*((D:ℝ)+3)*α ≤ K i y none
  source : ∀ i y z, G i (p z) → p (!z) = d y → 2*α ≤ K i y (some z)

omit [Fintype I] [Fintype Y] in
theorem Terms.menu (h : Terms u v p d K G D α η) (b : Bool) (c : C) :
    ∑ l : Offer E C, bit (wants u v p b l = c) ≤ (D:ℝ)+3 := by
  have hm : ∑ z : Bool, bit (p z = c) ≤ 2 := by
    rw [Fintype.sum_bool]
    linarith [bit_le (p true = c),bit_le (p false = c)]
  have hx : ∑ x : C, bit (x = c) = 1 := by simp [bit]
  have he : ∑ e, bit (endCell u v e b = c) ≤ (D:ℝ) := by
    unfold bit
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.degree b c
  simp only [Fintype.sum_sum_type,wants,hx]
  linarith

omit [Fintype I] [Fintype Y] in
theorem Terms.credit (h : Terms u v p d K G D α η) (i : I) (y : Y) :
    rebate u v p G α i (d y) ≤ K i y none := by
  by_cases he : ∃ l b, eligible u v p G i l ∧ wants u v p b l = d y
  · obtain ⟨l,b,hl,hb⟩ := he
    refine le_trans ?_ (h.grant i y l b hl hb)
    unfold rebate
    rw [sum_comm,← show (Fintype.card Bool:ℝ)=2 by simp,← card_univ,
      mul_assoc,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun b _ => ?_
    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.menu b (d y)) h.cost)
    rw [mul_sum]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (bit_mono And.right) h.cost
  refine le_trans ?_ (h.nonneg i y none)
  exact (sum_eq_zero fun l _ => sum_eq_zero fun b _ => by
    rw [bit_false (fun ht => he ⟨l,b,ht⟩),mul_zero]).le

end AH.Label
