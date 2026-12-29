module

public import Pairing.IslandCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only the crossing entries contribute on either side of the interior difference -/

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
local notation "J₀" => shore M r
local notation "K₁" => (shore M'ᵀ c')ᵀ

def rim (M : SqR σ) (r c : ι → σ) : SqR σ :=
  Matrix.of fun i x => if x ∈ Set.range c then shore M r i x else 0

variable {i j u z : σ}

omit [Fintype σ] [DecidableEq ι] in
theorem rim_ne (h : rim M r c i u ≠ 0) :
    i ∉ Set.range r ∧ u ∈ Set.range c ∧ M i u ≠ 0 := by
  rw [rim,Matrix.of_apply,shore,Matrix.of_apply] at h
  split at h
  · split at h
    · contradiction
    exact ⟨by assumption,by assumption,h⟩
  contradiction

omit [DecidableEq ι] in
theorem rim_size (hc : Function.Injective c) (i : σ) :
    leftSize (rim M r c) i = exposure M r c i := by
  rw [leftSize,exposure]
  by_cases he : i ∈ Set.range r
  · simp only [rim,Matrix.of_apply,shore,ite_eq_left he,ite_self,abs_zero,sum_const_zero]
  rw [ite_eq_right he,eq_comm]
  refine Fintype.sum_of_injective c hc _ _ ?_ ?_
  · intro z hz
    rw [rim,Matrix.of_apply,ite_eq_right hz,abs_zero]
  intro j
  rw [rim,Matrix.of_apply,ite_eq_left (show c j ∈ Set.range c from ⟨_,rfl⟩),
    shore,Matrix.of_apply,ite_eq_right he]

variable (h : Cover M M' r c r' c' χ)
include h

omit [Fintype σ] [DecidableEq σ] in
theorem Cover.delta_row (hu : u ∉ Set.range c) : Δ₀ u z = 0 := by
  rw [Matrix.sub_apply,island,island,inlay_row hu,inlay_row (show u ∉ Set.range c' by
    rw [← h.cs]; exact hu),sub_zero]

omit [Fintype σ] [DecidableEq σ] in
theorem Cover.delta_col (hz : z ∉ Set.range r') : Δ₀ u z = 0 := by
  rw [Matrix.sub_apply,island,island,inlay_col hz,inlay_col (show z ∉ Set.range r by
    rw [h.rs]; exact hz),sub_zero]

theorem Cover.rim_left : J₀ * Δ₀ = rim M r c * Δ₀ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Set.range c
  · rw [rim,Matrix.of_apply,ite_eq_left hx]
  rw [h.delta_row hx,mul_zero,mul_zero]

theorem Cover.rim_right : Δ₀ * K₁ = Δ₀ * (rim M'ᵀ c' r')ᵀ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Set.range r'
  · rw [Matrix.transpose_apply,Matrix.transpose_apply,rim,Matrix.of_apply,ite_eq_left hx]
  rw [h.delta_col hx,zero_mul,zero_mul]

end AH.Wick.Patch
