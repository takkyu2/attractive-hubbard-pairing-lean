module

public import Pairing.LoosePort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common distance weight when the finite source exceeds the cost of the diameter -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}

open Wick.Clock
variable {j : κ → σ}
local notation "H₀" => raisedLinks Λ f q s
local notation "P" => pieces H₀ A
local notation "xs" => x Λ A
local notation "ys" => y Λ A
local notation "xt" => ((recode Λ H₀ A) ∘ xs)
local notation "yt" => ((recode Λ H₀ A) ∘ ys)

def Steep (d : Label m X → Label m X → ℕ) (b s : ℝ) :=
  1 ≤ s ∧ ∀ a z, (b^10)^d a z ≤ s

omit [Fintype I] [AddCommGroup X] in
theorem steep_eventually (d : Label m X → Label m X → ℕ) (b : ℝ) :
    ∀ᶠ s in Filter.atTop, Steep d b s := by
  have h (a z) := Filter.eventually_ge_atTop ((b^10)^d a z)
  exact (Filter.eventually_ge_atTop (1:ℝ)).and (Filter.eventually_all.mpr
    fun a => Filter.eventually_all.mpr (h a))

omit [Fintype X] [AddCommGroup X] in
theorem moderate_step (hg : Geometry d) (hb : 1 ≤ b) (hy : b^4 ≤ Y)
    (z : Label m X) {i j : Label m X} (hij : d i j ≤ 4) :
    (b^10)^d i z ≤ Y^10 * (b^10)^d j z := by
  apply (pow_le_pow_right₀ (one_le_pow₀ hb) (hg.tri _ j _)).trans
  rw [pow_add,← pow_mul,mul_comm 10,pow_mul]
  have hh := (pow_le_pow_right₀ hb hij).trans hy
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 10) (by positivity)

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem steep_step {u : ℝ} (hs : Steep d b s) (hb : 1 ≤ b) (hy : 1 ≤ Y)
    (z i j : Label m X) (hu : |u| ≤ 1/s) :
    |u| * (b^10)^d i z ≤ Y^10 * (b^10)^d j z := by
  have hp := zero_lt_one.trans_le hs.1
  calc
    _ ≤ 1/s * s := mul_le_mul hu (hs.2 _ _) (by positivity) (by positivity)
    _ = 1 := one_div_mul_cancel hp.ne'
    _ ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy) (one_le_pow₀ (one_le_pow₀ hb))

end AH.Sweep.Beacon
