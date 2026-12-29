module

public import Pairing.ShadeExp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A moving bin paid at its duration even in the tilted walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}

variable [Fintype B] {u : B → ℝ}

theorem one_paid {V : Type} [Fintype V] {P : B → V → ℝ} {f : V → ℝ} (b : B)
    (hp : ∀ i v, 0 ≤ P i v) (hf : ∀ v, 0 ≤ f v)
    (he : ∑ v, f v * P b v ≤ t * ∑ v, P b v) :
    ∑ w : B → V, f (w b) * ∏ i, P i (w i) ≤ t * ∑ w : B → V, ∏ i, P i (w i) := by
  let p (i : B) (v : V) := if i = b then f v else 1
  let c (i : B) := if i = b then t else 1
  have hn (i v) : 0 ≤ p i v * P i v := mul_nonneg
    (by unfold p; split; exact hf v; exact zero_le_one) (hp i v)
  have hh : ∏ i, ∑ v, p i v * P i v ≤ ∏ i, c i * ∑ v, P i v := by
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun v _ => hn i v) fun i _ => ?_
    by_cases h : i = b
    · simpa [p,c,h] using he
    simp [p,c,h]
  rw [prod_mul_distrib,Fintype.prod_sum,Fintype.prod_sum] at hh
  simpa only [p,c,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using hh

def debit (I : Type) [Fintype I] (t : ℝ) := 2*(Fintype.card I:ℝ)*Real.exp 1*t

def move (v : Option (Dir I)) : ℝ := if v = none then 0 else 1

omit [Fintype I] in
theorem move_nn (v : Option (Dir I)) : 0 ≤ move v := by unfold move; split <;> simp

theorem debit_nn (I : Type) [Fintype I] (h : 0 ≤ t) : 0 ≤ debit I t := by
  unfold debit; positivity

theorem move_price {ξ : I → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) (ht : 0 ≤ t) :
    ∑ v, move v * tilt t ξ v ≤ debit I t * ∑ v, tilt t ξ v := by
  have h₁ (v) : 0 ≤ tilt t ξ v := mul_nonneg (poisson_nn ht _) (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := tilt t ξ) (fun v _ => h₁ v) (mem_univ none)) (debit_nn I ht))
  rw [Fintype.sum_option,show move (I := I) none = 0 from rfl,zero_mul,zero_add]
  apply (sum_le_sum (g := fun _ => Real.exp 1*t*tilt t ξ none) (fun j _ => ?_)).trans_eq
  · rw [sum_const,card_univ,dir_card,nsmul_eq_mul,debit]
    push_cast
    ring
  have he : direction ξ (some j) ≤ 1 := (le_abs_self _).trans (offset_bound hξ j)
  have h : tilt t ξ (some j) = Real.exp (direction ξ (some j))*t*tilt t ξ none := by
    simp [tilt,poisson,direction]
    ring
  rw [show move (some j) = 1 from rfl,one_mul,h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) ht) (h₁ _)

end AH.Census.Group.Heat.Motion
