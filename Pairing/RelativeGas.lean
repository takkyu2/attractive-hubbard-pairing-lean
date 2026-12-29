module

public import Pairing.PreparedScreen
public import Pairing.GasLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Local gas costs as differences of full electronic log weights -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Patch

theorem sameClock.mass_eq {X : Type} [Fintype X] {N : ℕ} {T T' : Record X N}
    (g : sameClock T T') (U β : ℝ) : Records.mass U β T = Records.mass U β T' := by
  unfold Records.mass Records.weight
  refine prod_congr rfl fun i _ => ?_
  cases hi : T i with
  | none => rw [(g.empty i).mp hi]
  | some p =>
    have he : T' i ≠ none := fun h => by have := (g.empty i).mpr h; rw [hi] at this; contradiction
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp he
    rw [hq]
    rfl

theorem log_estimate {A B C D a b c d ε r : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hc : |Real.log C - a - b| ≤ ε)
    (hd : |Real.log D - c - d| ≤ ε)
    (h : |Real.log (B/A) - Real.log (D/C)| ≤ r) :
    |Real.log (B/A) - ((c+d)-(a+b))| ≤ 2*ε + r := by
  rw [Real.log_div hD.ne' hC.ne'] at h
  rw [abs_le] at h hc hd ⊢
  constructor <;> linarith only [hc,hd,h]

variable {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  [LinearOrder σ] [Fintype σ] [LinearOrder τ] [Fintype τ] {N : ℕ}
  {δ : I → X} {t U μ β : ℝ} {a : I} {T T' : Record X N}
  {A : σ → Placed (Depth N (width X I)) X} {A' : τ → Placed (Depth N (width X I)) X}
  {b : ℝ}

local notation "L" => lines δ t U μ β T
local notation "M" => spacetime δ t U μ β a T
local notation "M₂" => spacetime δ t U μ β a T'
local notation "W" => weight δ t U μ β T A a
local notation "W₂" => weight δ t U μ β T' A' a

theorem comparison.logs (h : comparison δ t U μ β a T T' A A' b)
    {e e' k k' ε B : ℝ} (hc : 0 < W) (hd : 0 < W₂) (hb : 0 ≤ b)
    (h₁ : |Real.log W - e - k| ≤ ε) (h₂ : |Real.log W₂ - e' - k'| ≤ ε)
    (he : burden M (origin L A) (position L A) ≤ B) :
    (M₂).det ≠ 0 ∧
    |Real.log ((M₂).det^2/(M).det^2) - ((e'+k')-(e+k))| ≤ 2*ε + 4*(b*B) := by
  exact ⟨h.1,log_estimate hc hd h₁ h₂ (h.2.1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hb) (by norm_num)))⟩

end AH.Sweep.Panel
