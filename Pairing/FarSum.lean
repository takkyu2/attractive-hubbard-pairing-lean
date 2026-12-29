module

public import Pairing.FarMoves
public import Pairing.HeatWindows
public import Pairing.TimeGate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the two designated times on an arbitrary mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate


variable {I B : Type} [Fintype I] [Fintype B]
  {n : ℕ} {D : B → Bin n} {S : Finset (Coord n)} {H τ : ℝ}

theorem debits (I : Type) [Fintype I] (hp : fills S D) (hH : duration S τ ≤ H) :
    ∑ b, debit I (ticks D τ b) ≤ debit I H := by
  unfold debit ticks
  rw [← mul_sum,hp.duration]
  exact mul_le_mul_of_nonneg_left hH (by positivity)

theorem pairs_budget {v : B → ℝ} (p : Finset (B × B)) (hv : ∀ i, 0 ≤ v i) (hH : ∑ i, v i ≤ H) :
    ∑ a : p, v a.val.1 * v a.val.2 ≤ H^2 := by
  have h₀ := sum_nonneg (s := univ) fun i _ => hv i
  rw [sq]
  apply le_trans _ (mul_le_mul hH hH h₀ (h₀.trans hH))
  have e : ∑ a : B × B, v a.1 * v a.2 = (∑ i, v i) * ∑ i, v i := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul]
  rw [← e,← Finset.sum_subtype p (by simp : ∀ a, a ∈ p ↔ a ∈ p) (fun a => v a.1 * v a.2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (hv _) (hv _)

end AH.Census.Group.Heat.Motion
