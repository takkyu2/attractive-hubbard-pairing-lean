module

public import Pairing.PlateTotal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Open and winding comparisons under an arbitrary observed marginal -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

variable {P : Book Prod.fst tip (Park.pins a) J} {j : J} {T : Rates η D}
  {w : Stream n} {bgt : ℝ} {A : J → Prop} {idx : Ω → J} {curr : Ω → Park.Field n}

open Park

structure Sound (T : Rates η D) (P : Book Prod.fst tip (pins a) J)
    (μ : Mean Ω) (idx : Ω → J) (curr : Ω → Park.Field n) (Z : ℝ) : Prop where
  law : P.Observed μ idx curr Z
  pos : 0 < Z
  bounded : Bounded T P
  safe : Safe μ (fun o => T.dial (P.N (idx o))) curr

namespace Sound

variable (h : Sound T P μ idx curr Z)
include h

theorem earns (U : Trial w bgt) :
    1/2 ≤ μ (fun o => prizeAt T P U (idx o) (curr o)) :=
  h.safe.premium (fun _ => le_rfl) U

theorem kept (U : Trial w bgt) (hA : μ (fun o => bit (¬A (idx o))) ≤ 1/4) :
    Z/4 ≤ P.sum none (credit T P U A) := by
  have hl (o) : prizeAt T P U (idx o) (curr o) ≤
      credit T P U A (idx o) (curr o) + bit (¬A (idx o)) := by
    by_cases he : A (idx o)
    · simp [credit,bit,he]
    simpa [credit,bit,he] using at_most T P U (idx o) (curr o)
  have hh := (h.earns U).trans (μ.mono hl)
  rw [μ.add] at hh
  rw [← h.law,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) h.pos.le

theorem pair (hA : μ (fun o => bit (¬A (idx o))) ≤ 1/4) :
    reward 192 * (1+(QXY.R a:ℝ)) ^ (-(384*softness) : ℝ) * (Z/4) ≤
      P.made A true + P.made A false := by
  rw [← reward_path]
  exact (mul_le_mul_of_nonneg_left (h.kept _ hA)
    (reward_pos (lengthCost a)).le).trans (h.bounded.pair A)

theorem wind (d : Bool) (v : J → ℝ) :
    reward 8 / 32 ≤ μ (fun o => (v (idx o) + crossings n (curr o) d)^2) := by
  have hh := h.bounded.turn d v
  rw [← h.law,← h.law] at hh
  apply le_of_mul_le_mul_left _ h.pos
  have h₁ := mul_le_mul_of_nonneg_left (h.earns (around n d)) h.pos.le
  linarith only [mul_le_mul_of_nonneg_left h₁ (reward_pos 8).le,hh]

end Sound
end AH.Plate
