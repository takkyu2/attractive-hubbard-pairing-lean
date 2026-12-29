module

public import Pairing.SightMesh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential simultaneous bounds for all marked failures of the individual probe tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))
local notation "Z₀" => Z δ t U μ β
def clumps (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  if Measured g t U μ β b i m k R then markers g t U μ β b i m k R else univ

variable (i)

theorem clumps_law (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      Cloud (clumps (n := n) g t U μ β b i m k) (probMass δ t U μ β i)
        (4*Z₀) (fun p => toll b (span (length g) p)) := by
  have hz := Z_pos δ t U μ β
  have hb' : 0 < b := by linarith
  have he (P : Finset (Bond m X)) := measured_law g hd i m ht hU hμ hβ hb'
    (ε := Z₀ * ∏ p ∈ P, toll b (span (length g) p))
    (mul_pos hz (prod_pos (fun _ _ => by unfold toll; positivity)))
  filter_upwards [torus_packing g i hs hd ht hU hμ hβ hb hc ha,Filter.eventually_all.mpr he]
    with N h hh n k j hn hj hk hk'
  refine ⟨fun _ => prob_nn ..,fun _ => by unfold toll; positivity,fun P => ?_⟩
  have ha' := add_le_add (h n k j hn hj hk hk' P) (hh P n k hn)
  apply le_trans _ (ha'.trans_eq (by ring))
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hp := prob_nn δ t U μ β i R
  by_cases hR : Measured g t U μ β b i m k R
  · simp [clumps,hR]
  rw [ite_eq_left hR]
  split <;> split <;> linarith only [hp]

end AH.Sweep.Beacon
