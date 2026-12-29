module

public import Pairing.BankClose
public import Pairing.SightRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The electronic kernel test at the height required for arbitrary inverse probes -/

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
local notation "V₀" => signal δ t β b k d T A r
local notation "D₀" => (expense t β b m * rate b (d (Prod.fst r) (Prod.snd r)))

variable {Y : ℝ}
local notation "Σ₀" => (boosted t β Y m * rate b (d (Prod.fst r) (Prod.snd r)))
local notation "E₀" => boosted t β Y m

def levelAt (δ : I → X) (t β b Y : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A : Board X I n) (r : Bond m X) :=
  tone δ t β k T A r / (4 * (boosted t β Y m * rate b (d (Prod.fst r) (Prod.snd r))))

local notation "γ₀" => levelAt δ t β b Y k d T A r

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem boosted_pos (t β : ℝ) (hy : 0 < Y) (m : ℕ) : 0 < boosted t β Y m :=
  mul_pos (by positivity) (expense_pos _ _ hy _)

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem standard_pos (hb : 0 < b) (hy : 0 < Y) : 0 < Σ₀ :=
  mul_pos (boosted_pos _ _ hy _) (rate_pos hb _)

theorem ordinary_high (hb : 0 < b) (hy : 1 ≤ Y) (hu : b ≤ Y) (h : 1/2 ≤ γ₀) :
    1/2 ≤ V₀ := by
  have hr : 0 < Σ₀ := standard_pos hb (by linarith)
  have hd : 0 < D₀ := reference hb
  have hv := (le_div_iff₀ (by positivity : 0 < 4*Σ₀)).mp h
  apply (le_div_iff₀ (by positivity : 0 < 4*D₀)).mpr
  have he : expense t β b m ≤ boosted t β Y m := by
    apply le_trans _ (le_mul_of_one_le_left (expense_pos _ _ (by linarith : 0 < Y) _).le
      (one_le_pow₀ hy))
    unfold expense
    gcongr
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (rate_pos hb _).le) (by norm_num)) (by norm_num)) hv

theorem level_eye (hb : 0 < b) (hy : 0 < Y) (h : γ₀ ≤ 2) (w : Bool × Bool × Bool) :
    B₀ w ≤ 8*E₀ * rate b (d (Prod.fst r) (Prod.snd r)) := by
  have hr : 0 < Σ₀ := standard_pos hb hy
  have hf := (div_le_iff₀ (by positivity : 0 < 4*Σ₀)).mp h
  exact (beam_le w).trans (hf.trans_eq (by ring))

def LitAt (δ : I → X) (t β b Y : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A : Board X I n) (x : Label m X) :=
  ∀ y, levelAt δ t β b Y k d T A (x,y) ≤ 2

theorem LitAt.of_pass {J : ℕ} [NeZero J] (f : Bond m X → Fin J)
    (h : ∀ y, levelAt δ t β b Y k d T A (x,y) ≤ Veil.Gate.tick (f (x,y))) :
    LitAt δ t β b Y k d T A x :=
  fun y => (h y).trans (Veil.Gate.tick_range _).2.le

theorem LitAt.pair (hd : Geometry d) (hb : 0 < b) (hy : 0 < Y)
    (hL : LitAt δ t β b Y k d T A x ∨ LitAt δ t β b Y k d T A y)
    (f h : Index X I → X) (hf : f = head δ ∨ f = tail δ) (hh : h = head δ ∨ h = tail δ) :
    tension (edgeMeasure f t β k T y) (edgeMeasure h t β k T x)
      (A⁻¹.map abs) ≤ 8*E₀ * rate b (d x y) := by
  obtain ⟨v,rfl⟩ := sensor_of hf
  obtain ⟨w,rfl⟩ := sensor_of hh
  rcases hL with hx|hz
  · exact level_eye hb hy (hx y) (false,v,w)
  rw [hd.swap x y]
  exact level_eye hb hy (hz x) (true,v,w)

end AH.Sweep.Beacon
