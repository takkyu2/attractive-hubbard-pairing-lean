module

public import Pairing.ShadeTotal
public import Pairing.HeatLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear averaging of profiles over all possible seed positions -/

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

variable {M N A : Type} [Fintype M] [Fintype N] [Fintype A]
  {s : M → ℝ} {l : N → ℝ} {γ a b : ℝ}
local notation "Ω" => Word M I → Word N I → ℝ
local notation "P₀" => price I (∑ m, s m) q * price I (∑ n, l n) q

omit [NeZero L] in
theorem weighted_sum (s : M → ℝ) (l : N → ℝ) (q : ℝ) (f : A → Ω) :
    ∑ i, weighted g s l q (f i) = weighted g s l q (fun m n => ∑ i, f i m n) := by
  simp only [weighted,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [NeZero L] in
theorem weighted_le (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    {f h : Ω} (he : ∀ m n, f m n ≤ h m n) :
    weighted g s l q f ≤ weighted g s l q h := by
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he _ _)
      (mul_nonneg (run_nn hs _ _) (run_nn hl _ _)))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem weighted_constant (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1) (ha : 0 ≤ a) :
    weighted g s l q (fun _ _ => a) ≤ a * P₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (moment g hq hq' hs hs') (moment g hq hq' hl hl')
      (sum_nonneg fun _ _ => mul_nonneg (run_nn hl _ _) (Real.exp_pos _).le)
      (price_pos I _ _).le) ha)
  rw [Finset.sum_mul]
  simp only [weighted,excursion,Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_of_eq (by ring)

theorem weighted_total (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1)
    {f : A → Ω} (ha : 0 ≤ a) (he : ∀ m n, ∑ i, f i m n ≤ a) :
    ∑ i, weighted g s l q (f i) ≤ a * P₀ := by
  rw [weighted_sum]
  exact (weighted_le g hs hl (h := fun _ _ => a) he).trans
    (weighted_constant g hq hq' hs hl hs' hl' ha)

end AH.Census.Group.Heat.Motion
