module

public import Pairing.MeterLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sparsity in the electron measure of raised thresholds and near-threshold reads -/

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

variable {C : Type} [Fintype C] {ρ : C → C → ℕ} {F : Label m X → C}
  {A : Finset (Label m X)} {B M K D J : ℕ} {p : ℝ}

variable {Y : ℝ}

def readLevel (δ : I → X) (t U μ β b Y : ℝ) (i : I) (k : ℕ)
    (d : Label m X → Label m X → ℕ) (T : Record X (side n)) :=
  levelAt δ t β b Y k d T (spacetime δ t U μ β i T)

theorem level_cover (hb : 1 ≤ b) (hy : b ≤ Y) (hd : ∀ x y, d x y ≤ length g x y)
    (A : Finset (Label m X)) :
    Veil.Lens.covered (length g) A (readLevel δ t U μ β b Y i k d)
      (clumps (n := n) g t U μ β b i m k) :=
  fun _ _ _ h => paid_signal g hb hd (ordinary_high (zero_lt_one.trans_le hb) (hb.trans hy) hy h)

open Veil
variable (i) [NeZero J]
theorem rare_levels (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b) (hy : b ≤ Y)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U)
    (hw : ∀ x y, d x y ≤ length g x y)
    (hρ : Veil.Measure ρ) (hg : Growth ρ B)
    (hF : ∀ x y, ρ (F x) (F y) ≤ length g x y)
    (hA : ∀ x, (A.filter fun i => F i = x).card ≤ M)
    (hq : 0 ≤ q) (h₁ : q ≤ 1) (hp : 0 ≤ p)
    (h₂ : 3*(Lens.charge B M:ℝ)*q ≤ tighten p) (h₃ : 8/b ≤ q^(K+10))
    (h₄ : 1 ≤ q^D * J) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∃ hz : 0 < (samples δ t U μ β i (side n)).total,
        Rare (Veil.Gate.choose ((samples δ t U μ β i (side n)).law hz) J (Bond m X)) ρ
          (Lens.impact ρ (length g) F A K D q (readLevel δ t U μ β b Y i k d)) p := by
  have hv : 1 ≤ b := by linarith
  have hh (x : Label m X) : ∑ z, (1/2:ℝ)^length g z x ≤ 256 := by
    simp_rw [fun z => length_swap g z x]
    exact length_sum g hd x
  filter_upwards [clumps_grant (i := i) (g := g) hs hd ht hU hμ hβ hb hc ha]
    with N h n k j hn hj he hk
  obtain ⟨hz,hL⟩ := h n k j hn hj he hk
  exact ⟨hz,Lens.exceptional hρ hg hh hA hq h₁ h₂ (geometry g) hF hv h₃ hp h₄ hL
    (level_cover g hv hy hw A)⟩

end AH.Sweep.Beacon
