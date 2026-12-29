module

public import Pairing.MeterFar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Difference of the actual gate integrals at fixed clock positions -/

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

variable {Y : ℝ}
local notation "Σ₀" => (boosted t β Y m * rate b (d (Prod.fst r) (Prod.snd r)))
local notation "γ₀" => levelAt δ t β b Y k d T A r
local notation "γ₁" => levelAt δ t β b Y k d T' A' r
local notation "E₀" => boosted t β Y m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "Q₀" => (Matrix.map (A⁻¹) abs)
local notation "Q₁" => (Matrix.map (A'⁻¹) abs)
local notation "Q₂" => (Matrix.map (A'⁻¹-A⁻¹) abs)
local notation "W₀" => envelope d b
local notation "P₀" => dialPad f t β m k T
local notation "P₁" => dialPad h t β m k T
local notation "tf" => (f = head δ ∨ f = tail δ)
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Gallery.diff (hf : tf) (hh : th) (ht : sameClock T T') (x y : Label m X) :
    |tension (edgeMeasure h t β k T y) (edgeMeasure f t β k T x) Q₀ -
      tension (edgeMeasure h t β k T' y) (edgeMeasure f t β k T' x) Q₁| ≤
        (P₀ᵀ * Q₂ * P₁) x y := by
  have hz : Controls (Q₁-Q₀) Q₂ := by
    intro i j
    exact abs_abs_sub_abs_le (A'⁻¹ i j) (A⁻¹ i j)
  have hs := (((G.pad hf).rev.mul hz).mul (G.pad hh).nn) x y
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] at hs
  rw [same_edge ht.swap,same_edge ht.swap,abs_sub_comm]
  rw [double_entry P₁ P₀ᵀ Q₁,double_entry P₁ P₀ᵀ Q₀] at hs
  exact hs

omit G in
theorem level_drift (hd : Geometry d) (hb : 0 < b) (hy : 0 < Y) {ε : ℝ}
    (h₀ : ∀ x y, ((x,y) = r ∨ (y,x) = r) →
      ∀ f h : Index X I → X, (f = head δ ∨ f = tail δ) → (h = head δ ∨ h = tail δ) →
        |tension (edgeMeasure h t β k T y) (edgeMeasure f t β k T x) Q₀ -
          tension (edgeMeasure h t β k T' y) (edgeMeasure f t β k T' x) Q₁| ≤
          E₀*(ε * W₀ x y)) :
    |γ₀ - γ₁| ≤ ε/4 := by
  have hr : 0 < Σ₀ := standard_pos hb hy
  rw [levelAt,levelAt,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Σ₀),
    div_le_iff₀ (by positivity)]
  apply tone_drift
  rintro ⟨w,v,z⟩
  cases w
  · exact (h₀ r.1 r.2 (.inl rfl) _ _ (sensor_cases δ z) (sensor_cases δ v)).trans_eq
      (by simp only [envelope,Matrix.of_apply]; ring)
  exact (h₀ r.2 r.1 (.inr rfl) _ _ (sensor_cases δ z) (sensor_cases δ v)).trans_eq
    (by simp only [envelope,Matrix.of_apply,hd.swap r.2 r.1]; ring)

end AH.Sweep.Beacon
