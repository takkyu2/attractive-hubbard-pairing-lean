module

public import Pairing.HeatDecay
public import Pairing.HeatCloud
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Smoothing by a free time margin, with an arbitrary intervening displacement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ} {σ : ℝ}
local notation "Θ" => ∑ b, u b

variable {q : ℝ}

def margin (I : Type) [Fintype I] (T σ q : ℝ) :=
  price I T q * (8/σ)^Fintype.card I * (4/q)^Fintype.card I

theorem margin_pos (I : Type) [Fintype I] (T : ℝ) (hs : 0 < σ) (hq : 0 < q) :
    0 < margin I T σ q := by unfold margin price; positivity

theorem smooth_margin (hq : 0 < q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hd : σ^2 ≤ Θ) (x z a : X) :
    kernel δ u (0 : I → ℝ) (x-z-a) ≤ margin I Θ σ q * cloud g q z x *
      Real.exp (q*mileage g a) := by
  have hp := off_diagonal g hq.le hq' hu hl hs hL hd (x-z-a)
  have hh := miles_delta g (x-z) a
  have hm : (mileage g (x-z) : ℝ) ≤ mileage g (x-z-a) + (mileage g a : ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (Real.exp_pos (q*mileage g (x-z-a)))
  apply hp.trans
  rw [margin,cloud,mul_assoc _ ((4/q)^Fintype.card I),
    mul_div_cancel₀ _ (by positivity : (4/q)^Fintype.card I ≠ 0),mul_assoc,mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  exact le_mul_of_one_le_right (mul_nonneg (price_pos I _ _).le (by positivity))
    (Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hm hq.le]))

end AH.Census.Group.Heat
