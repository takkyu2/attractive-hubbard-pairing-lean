module

public import Pairing.AveragedMinors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Distinct observation times in a restricted ensemble -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

open Fiber
variable {k : ℕ} {A B : Fin k → Fin n → ℝ} {q h : ℝ}
  {x y : Fin k → X}

local notation "P" => probMass δ t U μ β i
local notation "Z₀" => Z δ t U μ β

theorem probe_total (δ : I → X) (t μ : ℝ) (i : I) (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∑ R : Record X N, probMass δ t U μ β i R ≤ 2*Z δ t U μ β := by
  have hp := Z_pos δ t U μ β
  have he := grid_partition δ t U μ β i
  filter_upwards [he.eventually (ge_mem_nhds (show Z δ t U μ β < 2*Z δ t U μ β by linarith)),
    mass_nonneg X hU.le hβ.le] with N hn hm
  simpa only [probMass,fun R => abs_of_nonneg (hm R),grid_value] using hn

open Wire Wire.Many
variable {ε R₀ : ℝ}

def viable (δ : I → X) (U β R₀ : ℝ) {n k : ℕ}
    (A B : Fin k → Fin (side n) → ℝ) (x y : Fin k → X) (V : ℝ) :=
  ∀ v w, draw A v * draw B w ≠ 0 → ∃ p : Node n X → ℝ,
    Smooth δ p (dt (side n) * β * U/4) R₀ ∧ attenuation p v w x y ≤ V

theorem truncated (i : I) (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ)
    (hβ : 0 < β) (hR : 0 < R₀) (hc : 512*Fintype.card I*t*R₀ ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (A B : Fin k → Fin (side n) → ℝ) (x y : Fin k → X)
      (E : Finset (Record X (side n))) (V : ℝ), N = side n → side n = m+m →
      viable δ U β R₀ A B x y V →
      ∀ v w, Function.Injective v → Function.Injective w → (∀ a b, v a ≠ w b) →
      draw A v * draw B w ≠ 0 → subsetCost δ t U μ β i x y E v w ≤ 2*Z δ t U μ β * 32^k * V + ε := by
  filter_upwards [spatial_moment i k hs ht hU μ hβ hR hc hε] with
    N H n m A B x y E V hN hm hv v w h₁ h₂ h₃ h₄
  obtain ⟨p,hp,he⟩ := hv v w h₄
  have hz := Z_pos δ t U μ β
  have hh := H n m v w x y p hN hm h₁ h₂ h₃ (hN.symm ▸ hp)
  refine le_trans ?_ (hh.trans (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl))
  simp only [subsetCost,probMass,slice_eq v w x y h₃,grid_value]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

end AH.Sweep
