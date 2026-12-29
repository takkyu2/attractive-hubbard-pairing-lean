module

public import Pairing.SightMesh
public import Pairing.SightLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A large signal forces a rectangle test to fail in at least one direction -/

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
local notation "M₀" => spacetime δ t U μ β i T
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

local notation "P₀" => failed g t U μ β b i m k T
local notation "A₀" => signal δ t β b k d T M₀
local notation "w₁" => (expense t β b m * rate b (length g x y))

theorem Measured.tone (hh : Measured g t U μ β b i m k T)
    (h₁ : (x,y) ∉ P₀) (h₂ : (y,x) ∉ P₀) :
    tone δ t β k T M₀ (x,y) ≤ w₁ := by
  refine tone_le fun w => ?_
  rcases w with ⟨_|_,w,v⟩
  · exact hh.2 _ _ h₁ _ _ (sensor_cases _ w) (sensor_cases _ v)
  rw [length_swap]
  exact hh.2 _ _ h₂ _ _ (sensor_cases _ w) (sensor_cases _ v)

theorem Measured.fault (hh : Measured g t U μ β b i m k T) (hb : 1 ≤ b)
    (hd : ∀ x y, d x y ≤ length g x y) (hl : 1/2 ≤ A₀ (x,y)) :
    (x,y) ∈ P₀ ∨ (y,x) ∈ P₀ := by
  by_contra! he
  have hb' : 0 < b := by linarith
  have hw := expense_pos t β hb' m
  have hs := mul_pos hw (rate_pos hb' (d x y))
  rw [signal,le_div_iff₀ (by exact mul_pos (by norm_num) hs)] at hl
  have hr := (hh.tone g he.1 he.2).trans
    (mul_le_mul_of_nonneg_left (rate_anti hb (hd x y)) hw.le)
  dsimp only at hl
  linarith only [hl,hr,hs]

end AH.Sweep.Beacon
