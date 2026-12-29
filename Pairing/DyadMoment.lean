module

public import Pairing.DyadPeak
public import Pairing.DyadLayer
public import Pairing.ContactBins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A scale-independent moment bound for the maximum on one shell -/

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
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {D : Finset B}

def shellCost (I : Type) [Fintype I] :=
  (1 + 2*(Fintype.card I:ℝ)) * Real.exp 16 * Real.exp 1 * 2

def feePeak (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (D : Finset B) (σ : ℝ)
    (w : Word B I) := peak 𝒮 p u D w / (2*σ)

theorem peak_tail (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : Ordered 𝒮) (hs : 1 ≤ σ) (ht : elapsed u D ≤ 8*σ^2) (k : ℕ) :
    restricted (drift p) u (fun w => (k:ℝ) ≤ feePeak 𝒮 p u D σ w) ≤
      (1+2*d₀) * Real.exp 16 * Real.exp (-(2*k)) := by
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one hs
  have hr := drift_nn hp
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    apply le_trans _ (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (Real.one_le_exp_iff.mpr (by norm_num)))
    apply le_trans _ (law_le hr hu)
    refine sum_le_sum fun w _ => ?_
    split; exact le_rfl; exact law_nn hr hu _
  have h₀ : ∀ S ∈ sectionCuts 𝒮 D, elapsed u S ≤ 8*σ^2 := by
    intro S hS
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    exact (elapsed_mono hu inter_subset_right).trans ht
  have hh := wide hp (inv_pos.mpr hσ).le (inv_le_one_of_one_le₀ hs) hu
    (section_ordered hc D) h₀ (k*(2*σ))
  apply le_trans _ (hh.trans ?_)
  · exact restricted_le hr hu fun _ h => peak_leaves (by positivity)
      ((le_div_iff₀ (by positivity : 0 < 2*σ)).mp h)
  unfold tail
  rw [mul_assoc (1+2*d₀),← Real.exp_add,show -(σ⁻¹ * (k*(2*σ))-2*(σ⁻¹)^2*(8*σ^2)) =
    16 + -(2*(k:ℝ)) by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

theorem peak_mean (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : Ordered 𝒮) (hs : 1 ≤ σ) (ht : elapsed u D ≤ 8*σ^2) :
    mean (drift p) u (fun w => Real.exp (feePeak 𝒮 p u D σ w)) ≤ shellCost I :=
  layer_mean (drift_nn hp) hu (fun _ => div_nonneg peak_nn (by linarith only [hs]))
    (by positivity) (peak_tail hp hu hc hs ht)

end AH.Census.Group.Heat.Motion
