module

public import Pairing.IslandShore
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact two-sided formula for all components of the inverse difference -/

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
local notation "G₀" => M⁻¹
local notation "G₁" => M'⁻¹
local notation "J₀" => shore M r
local notation "K₁" => (shore M'ᵀ c')ᵀ

variable (h : Cover M M' r c r' c' χ)
  (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)

include h ha ha'

theorem Cover.island_resolvent : Δ₀ = D₀ * (M - M') * D₁ := by
  have h₀ : D₀ * M * D₁ = D₁ := island_act h.ri h.ci ha fun i hi j =>
    inlay_row (by rw [← h.cs]; exact hi)
  have h₁ : D₀ * (M' * D₁) = D₀ := act_island h.ri' h.ci' ha' fun j hj i =>
    inlay_col (by rw [h.rs]; exact hj)
  rw [Matrix.mul_sub,Matrix.sub_mul,h₀,Matrix.mul_assoc,h₁]

theorem Cover.recover : (M - J₀) * Δ₀ * (M' - K₁) = M - M' := by
  have h₀ : (M - J₀) * D₀ * (M - M') = M - M' := shore_left h.ri h.ci ha
    fun i hi j => sub_eq_zero.mpr (h.rows _ hi _)
  have h₁ : (M - M') * (D₁ * (M' - K₁)) = M - M' := shore_right h.ri' h.ci' ha'
    fun j hj i => sub_eq_zero.mpr (h.cols _ (by rw [h.cs]; exact hj) _)
  rw [h.island_resolvent ha ha',← Matrix.mul_assoc,← Matrix.mul_assoc,h₀,Matrix.mul_assoc,h₁]

theorem Cover.delta_all (hm : M.det ≠ 0) (hm' : M'.det ≠ 0) :
    G₁ - G₀ = Δ₀ - G₀ * (J₀ * Δ₀) - (Δ₀ * K₁) * G₁ + G₀ * (J₀ * Δ₀ * K₁) * G₁ := by
  have he : G₁ - G₀ = G₀ * (M - M') * G₁ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),one_mul,
      Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm'),mul_one]
  rw [he,← h.recover ha ha',← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (M' - K₁),
    Matrix.mul_sub G₀ M J₀,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),Matrix.sub_mul M' K₁,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm')]
  simp only [Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one,Matrix.mul_assoc]
  abel

end AH.Wick.Patch
