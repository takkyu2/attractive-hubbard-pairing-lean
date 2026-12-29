module

public import Pairing.IslandClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior probes see only the term with two boundary crossings -/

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

local notation "E₀" => exposure M r c
local notation "E₁" => exposure Mᵀ c r
local notation "T₀" => massAt f E₀
local notation "T₁" => massAt f E₁

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}
local notation "Q₀" => (Matrix.map (M⁻¹) abs)
local notation "Q₁" => (Matrix.map (M'⁻¹) abs)
local notation "Q₂" => (Matrix.map (M'⁻¹ - M⁻¹) abs)

theorem Cover.far_entry (h : Cover M M' r c r' c' χ)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
    (hm : M.det ≠ 0) (hm' : M'.det ≠ 0)
    {i j : σ} (hi : i ∉ Set.range c) (hj : j ∉ Set.range r') :
    Q₂ i j = |(G₀ * (J₀ * Δ₀ * K₁) * G₁) i j| := by
  have e₁ (u : σ) : (J₀ * Δ₀) u j = 0 := by
    simp only [Matrix.mul_apply,h.delta_col hj,mul_zero,sum_const_zero]
  have e₂ (v : σ) : (Δ₀ * K₁) i v = 0 := by
    simp only [Matrix.mul_apply,h.delta_row hi,zero_mul,sum_const_zero]
  have e₃ : (G₀ * (J₀ * Δ₀)) i j = 0 := by
    rw [Matrix.mul_apply]
    simp only [e₁,mul_zero,sum_const_zero]
  rw [Matrix.map_apply,h.delta_all ha ha' hm hm',Matrix.add_apply,Matrix.sub_apply,
    Matrix.sub_apply,h.delta_row hi,e₃,Matrix.mul_apply]
  simp only [e₂,zero_mul,sum_const_zero,sub_zero,zero_add]

omit [Fintype Ω] [DecidableEq σ] in
theorem Pad.replace {S R : SqR σ} (X Y : Matrix σ Ω ℝ) (x y : Ω)
    (he : ∀ i j, X i x ≠ 0 → Y j y ≠ 0 → S i j = R i j) :
    (Xᵀ * S * Y) x y = (Xᵀ * R * Y) x y := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Y j y = 0
  · rw [hj,mul_zero,mul_zero]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine congrArg (· * Y j y) (sum_congr rfl fun i _ => ?_)
  by_cases hi : X i x = 0
  · rw [Matrix.transpose_apply,hi,zero_mul,zero_mul]
  rw [he i j hi hj]

theorem Cover.both_cross (h : Cover M M' r c r' c' χ)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
    (hm : M.det ≠ 0) (hm' : M'.det ≠ 0)
    (g : Profile W C) (hx : Pad f X B) (hy : Pad f Y B)
    (ha₀ : 0 ≤ a) (hu : Facing M M' r c r' c' f W a)
    {x y : Ω} (hi : ∀ i, X i x ≠ 0 → i ∉ Set.range c) (hj : ∀ j, Y j y ≠ 0 → j ∉ Set.range r') :
    |(Xᵀ * Q₂ * Y) x y| ≤ a * ((Xᵀ * Q₀ * T₀) * (W * (T₁ᵀ * Q₁ * Y))) x y := by
  have h₀ : Controls G₀ Q₀ := fun _ _ => le_rfl
  have h₁ : Controls G₁ Q₁ := fun _ _ => le_rfl
  have h₂ := hx.controlled hy ((h₀.mul (hu.both h g ha₀)).mul h₁) x y
  rw [Pad.replace X Y x y (R := Matrix.map (G₀ * (J₀ * Δ₀ * K₁) * G₁) abs)
    (fun i j hh he => h.far_entry ha ha' hm hm' (hi i hh) (hj j he))]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.smul_apply,smul_eq_mul] at h₂ ⊢
  exact h₂

end AH.Wick.Patch
