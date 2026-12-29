module

public import Pairing.IslandId
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ambient equation restricted to the interior rows or columns -/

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
local notation "J₀" => shore M r

variable (hr : Function.Injective r) (hc : Function.Injective c)
  (ha : (M.submatrix r c).det ≠ 0)
include hr hc ha

theorem shore_left {A : SqR σ} (h : ∀ u, u ∉ Set.range r → ∀ z, A u z = 0) :
    (M - J₀) * D₀ * A = A := by
  ext i j
  by_cases hi : i ∈ Set.range r
  · have he (k : σ) : ((M - J₀) * D₀) i k = (1 : SqR σ) i k := by
      rw [← island_right hr hc ha hi]
      simp only [Matrix.mul_apply,Matrix.sub_apply,shore,Matrix.of_apply,ite_eq_left hi,sub_zero]
    conv => rhs; rw [← Matrix.one_mul A]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [he]
  simp only [Matrix.mul_apply,Matrix.sub_apply,shore,Matrix.of_apply,ite_eq_right hi,
    sub_self,zero_mul,sum_const_zero,h i hi]

theorem shore_right {A : SqR σ} (h : ∀ z, z ∉ Set.range c → ∀ u, A u z = 0) :
    A * (D₀ * (M - (shore Mᵀ c)ᵀ)) = A := by
  ext i j
  by_cases hj : j ∈ Set.range c
  · have he (k : σ) : (D₀ * (M - (shore Mᵀ c)ᵀ)) k j = (1 : SqR σ) k j := by
      rw [← island_left hr hc ha hj]
      simp only [Matrix.mul_apply,Matrix.sub_apply,shore,Matrix.transpose_apply,Matrix.of_apply,
        ite_eq_left hj,sub_zero]
    conv => rhs; rw [← Matrix.mul_one A]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [he]
  simp only [Matrix.mul_apply,Matrix.sub_apply,shore,Matrix.transpose_apply,Matrix.of_apply,
    ite_eq_right hj,sub_self,mul_zero,sum_const_zero,h j hj]

end AH.Wick.Patch
