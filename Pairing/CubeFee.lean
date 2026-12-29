module

public import Pairing.CubePeel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential moment for all components read by both routes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

theorem Sparse.peel (h : Sparse μ X c q) (hc : 0 ≤ c) (hq : 0 ≤ q) (hg : 1 ≤ g)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : choices*(g*q) ≤ ε/4)
    (D B C : Finset (Cell n)) :
    μ (fun o => premium g (X o) D B C) ≤ c*q^D.card * fee ε B C := by
  induction B using Finset.induction_on generalizing D with
  | empty => simpa only [premium,shared_nil,card_empty,pow_zero,mul_one,fee,prod_empty] using h D
  | @insert x B hx ih =>
    apply (μ.mono fun o => premium_step hg (X o) D B C x).trans
    rw [μ.add,μ.total (fun P o => g^P.card * premium g (X o) (D ∪ P) B C)]
    have hh := charge_node hc hq hg he he' hs D B C x
    have h₁ (P : Finset (Cell n)) (_ : P ∈ animals x D C) :=
      mul_le_mul_of_nonneg_left (ih (D ∪ P)) (pow_nonneg (zero_le_one.trans hg) P.card)
    simp only [Mean.scale]
    refine (add_le_add (ih D) ((sum_le_sum h₁).trans hh)).trans_eq ?_
    rw [fee,fee,prod_insert hx]
    ring

def closeSum (B C : Finset (Cell n)) := ∑ x ∈ B, nearby x C

theorem fee_le (he : 0 ≤ ε) (B C : Finset (Cell n)) :
    fee ε B C ≤ Real.exp (2*ε*closeSum B C) := by
  rw [closeSum,mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one
    (mul_nonneg (by positivity) (nearby_nn ..)))
  exact fun x _ => (add_comm ..).trans_le (Real.add_one_le_exp _)

theorem Sparse.common (h : Sparse μ X c q) (hc : 0 ≤ c) (hq : 0 ≤ q) (hg : 1 ≤ g)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : choices*(g*q) ≤ ε/4)
    (B C : Finset (Cell n)) :
    μ (fun o => g^(shared (X o) ∅ B C).card) ≤ c * Real.exp (2*ε*closeSum B C) := by
  have hh := h.peel hc hq hg he he' hs ∅ B C
  simp only [premium,bit_true (empty_subset _),one_mul,card_empty,pow_zero,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (fee_le he B C) hc)

end AH.Cubic
