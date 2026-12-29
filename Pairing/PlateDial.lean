module

public import Pairing.PlateSparse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keep the exact capacities even on lists of vanishing price -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

namespace Rates

variable (T : Rates η D) (N : Bond n → ℕ)

def small := ∀ e, (N e : ℝ) ≤ D*T.H

def tariff := if T.small N then T.b else ∑ e, (N e:ℝ)

theorem limit (e : Bond n) : (N e:ℝ) ≤ Real.exp (T.tariff N) * T.R := by
  rw [tariff]
  split
  next h => exact (h e).trans T.cap
  have h₁ : (N e:ℝ) ≤ ∑ e, (N e:ℝ) :=
    single_le_sum (f := fun e => (N e:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)
  have h₂ : 1 ≤ (T.R:ℝ) := by exact_mod_cast T.gap.pos
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le h₂)
  exact (h₁.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

def dial : Tie.Dial (Bond n) where
  n := N
  h := T.h
  m := 1000000*T.h
  R := T.R
  δ := Risk.margin Risk.required
  ζ := softness
  b := T.tariff N
  gap := T.gap
  sep := by omega
  hz := soft_pos
  cap := T.limit N

theorem ready (h : T.small N) : Park.Ready (T.dial N) 20736 := by
  refine ⟨T.hpos,le_rfl,le_rfl,by norm_num,gamma_size,?_⟩
  simp only [Tie.Dial.unitCost,dial,tariff,ite_eq_left h]
  exact T.budget

end Rates
end AH.Plate
