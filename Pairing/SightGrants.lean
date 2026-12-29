module

public import Pairing.SightLaw
public import Pairing.SightCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform prices in the probability law of the original electronic records -/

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

variable {C : Type} [Fintype C] {ρ : C → C → ℕ} {F : Label m X → C}
  {A : Finset (Label m X)} {B M K D J : ℕ} {p : ℝ}

variable (i)
omit [Fintype C] in
theorem clumps_grant (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∃ hz : 0 < (samples δ t U μ β i (side n)).total,
        Cubic.Grants ((samples δ t U μ β i (side n)).law hz)
          (clumps g t U μ β b i m k) 8 (fun r => toll b (span (length g) r)) := by
  have hv := Z_pos δ t U μ β
  filter_upwards [clumps_law (i := i) (g := g) hs hd ht hU hμ hβ hb hc ha,eventually_mass δ t μ i hU hβ]
    with N h he n k j hn hj he' hk
  obtain ⟨htot,_⟩ := he
  subst N
  have hh := h n k j rfl hj he' hk
  have hz := (half_pos hv).trans_le htot
  refine ⟨hz,cloud_grants hh (fun _ _ => prob_nn ..) hz ?_⟩
  change 4 * Z₀ ≤ 8 * (samples δ t U μ β i (side n)).total
  linarith only [htot]

end AH.Sweep.Beacon
