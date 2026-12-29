module

public import Pairing.Island
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restriction identities for the zero extended inverse -/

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

variable {u z : σ} (hr : Function.Injective r) (hc : Function.Injective c)
  (ha : (M.submatrix r c).det ≠ 0)

include hr hc ha

theorem island_left (hz : z ∈ Set.range c) : (D₀ * M) u z = (1 : SqR σ) u z := by
  obtain ⟨j,rfl⟩ := hz
  by_cases hu : u ∈ Set.range c
  · obtain ⟨i,rfl⟩ := hu
    rw [island,inlay_left hc hr]
    simp only [Matrix.one_apply,hc.eq_iff]
    change ((M.submatrix r c)⁻¹ * (M.submatrix r c)) i j = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_apply]
  have hn : u ≠ c j := fun he => hu ⟨_,he.symm⟩
  simp only [island,Matrix.mul_apply,inlay_row hu,zero_mul,sum_const_zero,Matrix.one_apply,ite_eq_right hn]

theorem island_right (hu : u ∈ Set.range r) : (M * D₀) u z = (1 : SqR σ) u z := by
  obtain ⟨i,rfl⟩ := hu
  by_cases hz : z ∈ Set.range r
  · obtain ⟨j,rfl⟩ := hz
    rw [island,inlay_right hc hr]
    simp only [Matrix.one_apply,hr.eq_iff]
    change ((M.submatrix r c) * (M.submatrix r c)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_apply]
  have hn : r i ≠ z := fun he => hz ⟨_,he⟩
  simp only [island,Matrix.mul_apply,inlay_col hz,mul_zero,sum_const_zero,Matrix.one_apply,ite_eq_right hn]

theorem island_act {A : SqR σ} (h : ∀ u, u ∉ Set.range c → ∀ z, A u z = 0) :
    D₀ * M * A = A := by
  calc
    _ = (1 : SqR σ) * A := by
      ext i j
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ Set.range c
      · rw [island_left hr hc ha hz]
      rw [h z hz,mul_zero,mul_zero]
    _ = _ := one_mul _

theorem act_island {A : SqR σ} (h : ∀ z, z ∉ Set.range r → ∀ u, A u z = 0) :
    A * (M * D₀) = A := by
  calc
    _ = A * (1 : SqR σ) := by
      ext i j
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ Set.range r
      · rw [island_right hr hc ha hz]
      rw [h z hz,zero_mul,zero_mul]
    _ = _ := mul_one _

end AH.Wick.Patch
