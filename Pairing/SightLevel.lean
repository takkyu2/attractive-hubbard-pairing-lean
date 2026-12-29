module

public import Pairing.SightBond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative stability and both directions of access from a single scalar comparison -/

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

variable {A A' : Board X I n} {w : Bool × Bool × Bool}
local notation "B₀" => beam δ t β k T A r
local notation "S₀" => tone δ t β k T A r
local notation "S₁" => tone δ t β k T' A' r
local notation "V₀" => signal δ t β b k d T A r
local notation "V₁" => signal δ t β b k d T' A' r
local notation "D₀" => (expense t β b m * rate b (d (Prod.fst r) (Prod.snd r)))

local notation "B₁" => beam δ t β k T' A' r

theorem tone_drift {ε : ℝ} (h : ∀ w, |B₀ w - B₁ w| ≤ ε) : |S₀-S₁| ≤ ε := by
  have he : S₀ ≤ ε + S₁ := tone_le fun w =>
    (sub_le_iff_le_add.mp (abs_le.mp (h w)).2).trans (add_le_add le_rfl (beam_le _))
  have hf : S₁ ≤ ε + S₀ := tone_le fun w => by
    have hh := (abs_le.mp (h w)).1
    have ht := beam_le (δ := δ) (T := T) (A := A) (t := t) (β := β) (k := k) (r := r) w
    linarith only [hh,ht]
  exact abs_le.mpr ⟨by linarith only [hf],by linarith only [he]⟩

theorem signal_drift (hb : 0 < b) {ε : ℝ}
    (h : ∀ w, |B₀ w - B₁ w| ≤ ε * (4*D₀)) : |V₀-V₁| ≤ ε := by
  have hr : 0 < D₀ := reference hb
  rw [signal,signal,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*D₀),div_le_iff₀ (by positivity)]
  exact tone_drift h

theorem eye (hb : 0 < b) (h : V₀ ≤ 2) (w : Bool × Bool × Bool) :
    B₀ w ≤ 8*expense t β b m * rate b (d (Prod.fst r) (Prod.snd r)) := by
  have hr : 0 < D₀ := reference hb
  have hf := (div_le_iff₀ (by positivity : 0 < 4*D₀)).mp h
  exact (beam_le w).trans (hf.trans_eq (by ring))

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rate_anti (hb : 1 ≤ b) {a c : ℕ} (h : a ≤ c) : rate b c ≤ rate b a := by
  have hp : 0 < b := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ hb h) (pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl) _) (by positivity) (by positivity)

end AH.Sweep.Beacon
