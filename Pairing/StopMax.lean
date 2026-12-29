module

public import Pairing.StopPrice
public import Pairing.StopFirst
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # An exponential maximal inequality on any nested family of cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Stopping
open Records

variable {B V : Type} {S T : Finset B} {w w' : B → V}
  {P Q : B → V → ℝ}

variable [Fintype B] [Fintype V] {𝒮 : Finset (Finset B)} {f : B → V → ℝ}

def crosses (f : B → V → ℝ) (a : ℝ) (S : Finset B) (w : B → V) :=
  a ≤ ∑ b ∈ S, f b (w b)

omit [Fintype B] [Fintype V] in
theorem crosses_local (f : B → V → ℝ) (a : ℝ) : Local (crosses f a) := by
  intro S w w' he hx
  exact hx.trans_eq (sum_congr rfl fun b hb => congrArg _ (he b hb))

theorem stopped_sum (v₀ : V) (hc : Ordered 𝒮) (hp : Subprob P)
    (hf : ∀ b, ∑ v, P b v * Real.exp (f b v) ≤ 1) (a : ℝ) :
    ∑ p ∈ first v₀ 𝒮 (crosses f a), prefixMass P p ≤ Real.exp (-a) :=
  (first_front v₀ hc (crosses_local f a)).exponential hp v₀ hf
    (fun _ hp => (mem_filter.mp hp).2.2.1)

theorem maximal (v₀ : V) (hc : Ordered 𝒮) (hp : Subprob P)
    (hf : ∀ b, ∑ v, P b v * Real.exp (f b v) ≤ 1) (a : ℝ)
    {E : (B → V) → Prop} (he : ∀ w, E w → ∃ S ∈ 𝒮, crosses f a S w) :
    ∑ w, (if E w then bill P w else 0) ≤ Real.exp (-a) := by
  apply le_trans _ (((first_front v₀ hc (crosses_local f a)).union hp).trans
    (stopped_sum v₀ hc hp hf a))
  refine sum_le_sum fun w _ => ?_
  by_cases h : E w
  · rw [ite_eq_left h,ite_eq_left ((first_hit v₀ (crosses_local f a) w).mpr (he w h))]
  rw [ite_eq_right h]
  split; exact bill_nn hp.1 w; exact le_rfl

end AH.Census.Stopping
