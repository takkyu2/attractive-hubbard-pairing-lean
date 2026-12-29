module

public import Pairing.ShadeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncated exponential tests with a bound summed over every seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}

local notation "d₁" => Fintype.card I

variable {M N A : Type} [Fintype M] [Fintype N] [Fintype A]
  {s : M → ℝ} {l : N → ℝ} {γ a b : ℝ}
local notation "P₀" => price I (∑ m, s m) q * price I (∑ n, l n) q

variable (τ : A → ℝ) (fee : A → Word M I → Word N I → ℝ) (loc : A → Word M I → Word N I → X)
local notation "S₀" => signal g τ fee loc p
local notation "C₀" => scaleCost I

def gainTest (γ : ℝ) (v : ℝ) := Real.exp (γ*v) - 1

theorem gain_nonneg (hγ : 0 ≤ γ) (ha : 0 ≤ a) : 0 ≤ gainTest γ a :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hγ ha))

theorem gain_bound (hγ : 0 ≤ γ) (ha : 0 ≤ a) (he : γ*a ≤ 1) :
    gainTest γ a ≤ 2*γ*a := by
  have he' := abs_of_nonneg (mul_nonneg hγ ha)
  have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_le (he'.le.trans he))
  rw [he',← mul_assoc] at hh
  exact hh

variable [Fintype X] {f : X → Word M I → Word N I → ℝ}

theorem graded_signal (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hf : ∀ i m n, 0 ≤ fee i m n) (ht : ∀ i, 1 ≤ τ i)
    (hγ : 0 ≤ γ) (ha : ∀ x m n, 0 ≤ f x m n)
    (he : ∀ x m n, γ*f x m n ≤ 1) (hb : ∀ x m n, f x m n ≤ S₀ x m n) :
    ∑ x, weighted g s l q (fun m n => gainTest γ (f x m n)) ≤
      2*γ*(C₀ * ∑ i, weighted g s l q (fee i)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_signal g τ fee loc
    (p := p) hs hl hf ht) (by positivity : 0 ≤ 2*γ))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← weighted_mul]
  exact weighted_le g hs hl fun m n => (gain_bound hγ (ha x m n) (he x m n)).trans
    (mul_le_mul_of_nonneg_left (hb x m n) (by positivity))

theorem flat_signal (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1)
    (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 1 ≤ τ i)
    (hγ : 0 ≤ γ) (ha : ∀ x m n, 0 ≤ f x m n)
    (he : γ*(C₀ * ∑ i, w i / Real.sqrt (τ i)^d₁) ≤ 1)
    (hb : ∀ x m n, f x m n ≤ signal g τ (fun i _ _ => w i) loc p x m n) :
    ∑ x, weighted g s l q (fun m n => gainTest γ (f x m n)) ≤
      2*γ*(C₀ * ((∑ i, w i) * P₀)) := by
  have he' (x m n) : γ*f x m n ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hb _ _ _).trans (signal_le g τ
      (fun i _ _ => w i) loc (fun _ _ _ => hw _) _ _ _)) hγ).trans he
  apply (graded_signal g τ (fun i _ _ => w i) loc hs hl (fun _ _ _ => hw _) ht hγ ha he' hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (scaleCost_pos I).le
  rw [Finset.sum_mul]
  exact sum_le_sum fun _ _ => weighted_constant g hq hq' hs hl hs' hl' (hw _)

end AH.Census.Group.Heat.Motion
