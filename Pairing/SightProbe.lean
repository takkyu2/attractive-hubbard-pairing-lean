module

public import Pairing.SightBond

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Probe control when only the given ordered pair passes its rectangle test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} {n m l k : ℕ} {R : Record X (side n)}
  (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i R
local notation "b₀" => (dt (side n) * (β*t))
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))
local notation "m₀" => (width X I+1 : ℕ)

theorem partial_probe (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hq : 0 < q) (hb : 0 < b)
    (hr : q ≤ |(M₀).det|) (hs : 4*(m₀:ℝ)*b₀ ≤ 1)
    (x y : Label m X) (he : dt (side n)*C₀ ≤ rate b (length g x y))
    (hx : (x,y) ∉ failed g t U μ β b i m k R)
    (f h : Index X I → X) (hf : f = head δ ∨ f = tail δ) (hh : h = head δ ∨ h = tail δ) :
    tension (edgeMeasure f t β k R y) (edgeMeasure h t β k R x) (M₀⁻¹.map abs) ≤
      expense t β b m * rate b (length g x y) := by
  have ha : 0 < (side m:ℝ) := by unfold side; positivity
  have hy := gate_seven hd f hf y.2
  have hz := gate_seven hd h hh x.2
  have hp := rate_pos hb (length g x y)
  refine (double_rectangle ht hβ hμ hq hr hs ha (by unfold side; omega)
    (edgeMeasure_contact ht hβ f y) (edgeMeasure_contact ht hβ h x)
    (V := 2 * budget b (length g x y)) (fun j hj l hl => ?_)).trans ?_
  · rw [mem_singleton.mp (mem_filter.mp hl).2,mem_singleton.mp (mem_filter.mp hj).2]
    exact le_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hu := budget_pos hb (length g x y)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl he) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  trans 7*(7*((β*t/(side m:ℝ))^2 * (2*budget b (length g x y)) + rate b (length g x y)))
  · gcongr
  rw [expense,budget]
  exact le_of_eq (by ring)

end AH.Sweep.Beacon
