module

public import Pairing.RollOne
import Mathlib.Tactic.Positivity

/-! # Joint upper bounds by the conditional law of one row at a time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

def test (W : (I → Ω) → ℝ) (P : (I → Ω) → Prop) (f : I → Ω) :=
  if P f then W f else 0

variable {i : I} {P R : (I → Ω) → Prop}
variable (h : Dice p)
include h

theorem Dice.mono {V : (I → Ω) → ℝ} (hv : ∀ f, W f ≤ V f) : mean p W ≤ mean p V :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hv f) (h.nonneg f)

theorem Dice.peel (hP : ∀ f, refresh p i (test W P) f ≤ q * refresh p i W f)
    (hR : ∀ f x, R (update f i x) ↔ R f) :
    mean p (test W fun f => P f ∧ R f) ≤ q * mean p (test W R) := by
  rw [← h.refresh_eq i,← h.refresh_eq i (test W R),mean,mean,mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [mul_left_comm q]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg f)
  by_cases hr : R f
  · simpa only [test,refresh,hR,hr,and_true,ite_true] using hP f
  simp only [test,refresh,hR,hr,and_false,ite_false,mul_zero,sum_const_zero,le_refl]

theorem Dice.together {J : Finset E} (a : E → I) (hit : E → (I → Ω) → Prop)
    (hq : 0 ≤ q)
    (hs : ∀ e ∈ J, ∀ f, refresh p (a e) (test W (hit e)) f ≤ q * refresh p (a e) W f)
    (hi : ∀ e ∈ J, ∀ b ∈ J, e ≠ b → ∀ f x, hit b (update f (a e) x) ↔ hit b f) :
    mean p (test W fun f => ∀ e ∈ J, hit e f) ≤ q^J.card * mean p W := by
  induction J using Finset.induction_on with
  | empty => simp [test,mean]
  | @insert e J he ih =>
    simp only [forall_mem_insert,card_insert_of_notMem he,pow_succ',mul_assoc]
    refine (h.peel (hs e (mem_insert_self ..)) ?_).trans
      (mul_le_mul_of_nonneg_left (ih (fun b hb => hs b (mem_insert_of_mem hb))
        (fun b hb c hc => hi b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))) hq)
    intro f x
    exact forall_congr' fun b => forall_congr' fun hb =>
      hi e (mem_insert_self ..) b (mem_insert_of_mem hb) (fun h => he (h.symm ▸ hb)) f x

end AH.Roll
