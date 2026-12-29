module

public import Pairing.DyadPart
public import Pairing.DyadMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A deterministic bound for the sum of maxima over overlapping windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : ℕ → Finset B} {h : ℕ → ℝ}
local notation "w₀" => (fun i => feePeak 𝒮 p u (D (i+1) \ D i) (h i))
local notation "c₀" => (fun i => feePeak 𝒮 p u (D (i+1)) (h i))

omit [Fintype B]

theorem peak_step (hm : Monotone D) (hs : ∀ j, 1 ≤ h j)
    (hd : ∀ j, 2*h j ≤ h (j+1)) (n : ℕ) :
    c₀ (n+1) w ≤ c₀ n w / 2 + w₀ (n+1) w := by
  have hp : 0 < h n := zero_lt_one.trans_le (hs _)
  have hq : 0 < h (n+1) := zero_lt_one.trans_le (hs _)
  have hw := peak_partition (𝒮 := 𝒮) (w := w) (p := p) (u := u)
    (hm (Nat.le_succ (n+1)))
  dsimp only [feePeak]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 2*h (n+1))).trans
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have e (x y : ℝ) : x / y / 2 = x / (y*2) := by rw [div_mul_eq_div_div]
  rw [e]
  exact div_le_div_of_nonneg_left peak_nn (by positivity) (by linarith only [hd n])

theorem sum_peaks (hm : Monotone D) (he : D 0 = ∅) (hs : ∀ j, 1 ≤ h j)
    (hd : ∀ j, 2*h j ≤ h (j+1)) (n : ℕ) :
    ∑ j ∈ range n, c₀ j w ≤ 2 * ∑ j ∈ range n, w₀ j w := by
  have aux (k : ℕ) : (∑ j ∈ range (k+1), c₀ j w) + c₀ k w ≤
      2 * ∑ j ∈ range (k+1), w₀ j w := by
    induction k with
    | zero => simp [he,two_mul]
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ _ (k+1)]
      linarith only [ih,peak_step (p := p) (𝒮 := 𝒮) (u := u) (w := w) hm hs hd k]
  cases n with
  | zero => simp
  | succ k =>
    have h₀ : 0 ≤ c₀ k w := div_nonneg peak_nn (mul_nonneg (by norm_num) (zero_le_one.trans (hs _)))
    exact (le_add_of_nonneg_right h₀).trans (aux k)

end AH.Census.Group.Heat.Motion
