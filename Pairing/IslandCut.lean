module

public import Pairing.IslandDelta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An identity for the discrepancy at one exposed end -/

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
local notation "D₀" => island M r c
local notation "D₁" => island M' r' c'
local notation "Δ₀" => (D₁ - D₀)
local notation "F₀" => (wall M M' χ)

theorem wall_product (M M' : SqR σ) (χ : σ → ℝ) :
    wall M M' χ = diagonal χ * M' - M * diagonal χ := by
  ext
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  rfl

variable (h : Cover M M' r c r' c' χ)
  (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
include h ha ha'

theorem Cover.wall_product :
    D₀ * F₀ * D₁ = D₀ * diagonal χ - diagonal χ * D₁ := by
  have h₀ : D₀ * M * (diagonal χ * D₁) = diagonal χ * D₁ := by
    apply island_act h.ri h.ci ha
    intro i hi j
    rw [diagonal_mul,island,inlay_row (show i ∉ Set.range c' by rw [← h.cs]; exact hi),mul_zero]
  have h₁ : D₀ * diagonal χ * (M' * D₁) = D₀ * diagonal χ := by
    apply act_island h.ri' h.ci' ha'
    intro j hj i
    rw [mul_diagonal,island,inlay_col (show j ∉ Set.range r by rw [h.rs]; exact hj),zero_mul]
  rw [Patch.wall_product,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ M' D₁,h₁,← Matrix.mul_assoc D₀ M,Matrix.mul_assoc _ (diagonal χ) D₁,h₀]

theorem Cover.wall_entry (i j : σ) :
    Δ₀ i j = (1-χ i) * D₁ i j - D₀ i j * (1-χ j) - (D₀ * F₀ * D₁) i j := by
  rw [h.wall_product ha ha',Matrix.sub_apply,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  ring

end AH.Wick.Patch
