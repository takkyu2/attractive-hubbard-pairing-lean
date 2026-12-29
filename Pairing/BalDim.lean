module

public import Pairing.BalPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The baseline tests remain usable after a global partial placement -/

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

variable {Y : ℝ}
local notation "Σ₀" => (boosted t β Y m * rate b (d (Prod.fst r) (Prod.snd r)))
local notation "γ₀" => levelAt δ t β b Y k d T A r
local notation "E₀" => boosted t β Y m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "th" => (h = head δ ∨ h = tail δ)
local notation "𝒢" => Gallery δ t β b Y k d T A A' u v u' v' χ S

def Readable (δ : I → X) (t β b Y : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A : Board X I n) (x : Label m X) :=
  ∀ y, levelAt δ t β b Y k d T A (x,y) ≤ 3

theorem Gallery.readable (G : 𝒢) (hc : sameClock T T') (hx : LitAt δ t β b Y k d T A x) :
    Readable δ t β b Y k d T' A' x := by
  intro y
  have hv := (abs_le.mp (G.near_level hc (x,y))).1
  linarith only [hx y,hv]

theorem readable_eye (hb : 0 < b) (hy : 1024 ≤ Y)
    (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ Y^101)
    (hr : γ₀ ≤ 3) (w : Bool × Bool × Bool) :
    B₀ w ≤ Y^411 * rate b (d (Prod.fst r) (Prod.snd r)) := by
  have hp : 0 < Y := by linarith
  have ht : 0 < Σ₀ := standard_pos hb hp
  have hf := (div_le_iff₀ (by positivity : 0 < 4*Σ₀)).mp hr
  have he : 12*E₀ ≤ Y^411 := by
    rw [show 411 = 410+1 by decide,pow_succ]
    have hg := mul_le_mul_of_nonneg_left (show 2 ≤ Y by linarith) (by positivity : 0 ≤ Y^410)
    linarith only [(boost_hi hy hl hc).2.2,hg,show 0 ≤ Y^410 by positivity]
  exact (beam_le w).trans (hf.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right he (rate_pos hb _).le)))

theorem Readable.pair (hb : 0 < b) (hy : 1024 ≤ Y)
    (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ Y^101)
    (hL : Readable δ t β b Y k d T A x) (y : Label m X) :
    tension (edgeMeasure (tail δ) t β k T y) (edgeMeasure (head δ) t β k T x)
      (A⁻¹.map abs) ≤ Y^411 * rate b (d x y) := by
  exact readable_eye hb hy hl hc (hL y) (false,false,true)

end AH.Sweep.Beacon
