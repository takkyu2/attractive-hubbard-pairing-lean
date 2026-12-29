module

public import Pairing.IslandOuter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance gain without summing over all edited labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable [DecidableEq ι] [DecidableEq τ] [DecidableEq σ]

local notation "E₀" => exposure M r c
local notation "E₁" => exposure Mᵀ c r
local notation "T₀" => massAt f E₀
local notation "T₁" => massAt f E₁

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}
local notation "Q₀" => (Matrix.map (M⁻¹) abs)
local notation "Q₁" => (Matrix.map (M'⁻¹) abs)
local notation "Q₂" => (Matrix.map (M'⁻¹ - M⁻¹) abs)

omit [Fintype Ω] [DecidableEq σ] in
theorem massAt_zero {w : σ → ℝ} {Z : Matrix Ω σ ℝ} {z : Ω}
    (hz : ∀ i, w i ≠ 0 → f i ≠ z) (x : Ω) : (Z * massAt f w) x z = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp only [massAt,Matrix.of_apply,hi,ite_self,mul_zero]
  rw [massAt,Matrix.of_apply,ite_eq_right (hz i hi),mul_zero]

omit [DecidableEq σ] in
theorem far_total {w : σ → ℝ} {Z : Matrix Ω σ ℝ} {V : SqR Ω} {A : ℝ}
    (g : Profile W C) (h : Controls (Z * massAt f w) (H • W)) (hv : Controls V (E • W))
    (hh : 0 ≤ H) (he : 0 ≤ E) (hd : 0 ≤ D) (x y : Ω)
    (hw : ∀ u, w u ≠ 0 → W x (f u) ≤ D * W x y) (hs : ∑ z, W z y ≤ A) :
    ((Z * massAt f w) * (W * V)) x y ≤ H * (D * W x y) * (E*C) * A := by
  have hu (z : Ω) : |(Z * massAt f w) x z| ≤ H * (D * W x y) := by
    by_cases hz : ∃ i, w i ≠ 0 ∧ f i = z
    · obtain ⟨i,hi,rfl⟩ := hz
      exact (h x _).trans (mul_le_mul_of_nonneg_left (hw i hi) hh)
    rw [massAt_zero (fun i hi he => hz ⟨i,hi,he⟩),abs_zero]
    exact mul_nonneg hh (mul_nonneg hd (g.nn.pos _ _))
  have hn := g.nn.pos x y
  have hc := zero_le_one.trans g.cost
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc _ (E*C)]
  exact mul_le_mul (hu z) (g.left hv he z y) (abs_nonneg _) (mul_nonneg hh (mul_nonneg hd hn))

theorem Cover.far (h : Cover M M' r c r' c' χ)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
    (hm : M.det ≠ 0) (hm' : M'.det ≠ 0)
    (g : Profile W C) (hx : Pad f X B) (hy : Pad f Y B)
    (ha₀ : 0 ≤ a) (hu : Facing M M' r c r' c' f W a)
    (hl : Controls (Xᵀ * Q₀ * T₀) (H • W)) (hr : Controls (T₁ᵀ * Q₁ * Y) (E • W))
    (hh : 0 ≤ H) (he : 0 ≤ E) (hd : 0 ≤ D)
    {x y : Ω} (hi : ∀ i, X i x ≠ 0 → i ∉ Set.range c) (hj : ∀ j, Y j y ≠ 0 → j ∉ Set.range r')
    (hw : ∀ u, E₀ u ≠ 0 → W x (f u) ≤ D * W x y) {A : ℝ} (hs : ∑ z, W z y ≤ A) :
    |(Xᵀ * Q₂ * Y) x y| ≤ (a*H*E*C*A)*(D*W x y) := by
  apply (h.both_cross ha ha' hm hm' g hx hy ha₀ hu hi hj).trans
  apply (mul_le_mul_of_nonneg_left (far_total g hl hr hh he hd x y hw hs) ha₀).trans_eq
  ring

end AH.Wick.Patch
