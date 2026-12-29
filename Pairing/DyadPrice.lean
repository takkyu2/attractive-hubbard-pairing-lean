module

public import Pairing.DyadMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous tail of maxima on all dyadic shells -/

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
local notation "e₀" => (fun i => D (i+1) \ D i)
local notation "w₀" => (fun i => feePeak 𝒮 p u (D (i+1) \ D i) (h i))

omit [Fintype B] in
theorem pieces_disjoint (hm : Monotone D) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (e₀ i) (e₀ j) := by
  apply disjoint_left.mpr
  intro b hi hj
  obtain ⟨hi,h₁⟩ := mem_sdiff.mp hi
  obtain ⟨hj,h₂⟩ := mem_sdiff.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact h₂ (hm h hi)
  exact h₁ (hm h hj)

theorem shell_tensor (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : Ordered 𝒮) (hm : Monotone D) (hs : ∀ j, 1 ≤ h j)
    (ht : ∀ j < n, elapsed u (D (j+1)) ≤ 8*(h j)^2) :
    mean (drift p) u (fun w => ∏ j ∈ range n, Real.exp (w₀ j w)) ≤ (shellCost I)^n := by
  let F (j) (w) := Real.exp (w₀ j w)
  conv_rhs => rw [← card_range n]
  refine tensor (F := F) (D := e₀) (drift_nn hp) hu
    (fun i _ j _ => pieces_disjoint hm i j) ?_ (fun _ _ _ => (Real.exp_pos _).le) ?_
  · intro i _ w w' he
    simp only [F,feePeak,peak_agree (𝒮 := 𝒮) (p := p) (u := u) (fun _ _ => rfl) he]
  intro i hi v hv he
  have hh : elapsed v (e₀ i) = elapsed u (e₀ i) := sum_congr rfl he
  have ha : F i = fun w => Real.exp (feePeak 𝒮 p v (e₀ i) (h i) w) := by
    funext w
    have he' := peak_agree (𝒮 := 𝒮) (p := p) (w := w) he (fun _ _ => rfl)
    simp only [F,feePeak,he']
  rw [ha]
  apply peak_mean hp hv hc (hs i)
  rw [hh]
  exact (elapsed_mono hu sdiff_subset).trans (ht i (mem_range.mp hi))

theorem shell_charge (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : Ordered 𝒮) (hm : Monotone D) (hs : ∀ j, 1 ≤ h j)
    (ht : ∀ j < n, elapsed u (D (j+1)) ≤ 8*(h j)^2) (a : ℝ) :
    restricted (drift p) u (fun w => a ≤ ∑ j ∈ range n, w₀ j w) ≤
      (shellCost I)^n * Real.exp (-a) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ (shell_tensor hp hu hc hm hs ht)
  rw [restricted,Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  dsimp only
  rw [← Real.exp_sum]
  have hw := law_nn (drift_nn hp) hu w
  split
  next he => exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hw
  rw [zero_mul]; exact mul_nonneg hw (Real.exp_pos _).le

end AH.Census.Group.Heat.Motion
