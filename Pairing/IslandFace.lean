module

public import Pairing.IslandMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the change when at least one contact crosses the boundary -/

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

local notation "R₀" => rim M r c
local notation "S₁" => rim M'ᵀ c' r'
local notation "E₀" => exposure M r c
local notation "E₁" => exposure Mᵀ c r
local notation "T₀" => massAt f E₀
local notation "T₁" => massAt f E₁
local notation "L₀" => (Matrix.submatrix W id f)
local notation "P₀" => (Matrix.submatrix W f id)

def Facing (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ)
    (f : σ → Ω) (W : SqR Ω) (a : ℝ) :=
  ∀ u v i j, i ∈ Set.range c → j ∈ Set.range r' →
    (u = i ∨ rim M r c u i ≠ 0) → (v = j ∨ rim M'ᵀ c' r' v j ≠ 0) →
    (rim M r c u i ≠ 0 ∨ rim M'ᵀ c' r' v j ≠ 0) →
    |(island M' r' c' - island M r c) i j| ≤ a * W (f u) (f v)

variable (h : Cover M M' r c r' c' χ) (g : Profile W C)
  (ha : 0 ≤ a) (hh : Facing M M' r c r' c' f W a)
include h g ha hh

omit [Fintype σ] in
theorem Facing.apply {u v i j : σ}
    (hi : u = i ∨ R₀ u i ≠ 0) (hj : v = j ∨ S₁ v j ≠ 0) (he : R₀ u i ≠ 0 ∨ S₁ v j ≠ 0) :
    |Δ₀ i j| ≤ a * W (f u) (f v) := by
  by_cases h₀ : i ∈ Set.range c
  · by_cases h₁ : j ∈ Set.range r'
    · exact hh u v i j h₀ h₁ hi hj he
    rw [h.delta_col h₁,abs_zero]
    exact mul_nonneg ha (g.nn.pos _ _)
  rw [h.delta_row h₀,abs_zero]
  exact mul_nonneg ha (g.nn.pos _ _)

theorem Facing.left : Controls (J₀ * Δ₀) (a • (T₀ * L₀)) := by
  rw [h.rim_left]
  intro u v
  have hh' := around R₀ (1 : SqR σ) Δ₀ u v (m := a * W (f u) (f v)) (by
    intro i j hi hj
    have hz : j = v := by by_contra he; exact hj (by rw [Matrix.one_apply,ite_eq_right he])
    exact hh.apply h g ha (.inr hi) (.inl hz.symm) (.inl hi))
  rw [Matrix.mul_one,rim_size h.ci,show rightSize (1 : SqR σ) v = 1 by
    simp [rightSize,Matrix.one_apply,apply_ite abs],mul_one] at hh'
  rw [Matrix.smul_apply,smul_eq_mul,massAt_mul,Matrix.submatrix_apply,id_eq]
  exact hh'.trans_eq (by ring)

theorem Facing.right : Controls (Δ₀ * K₁) (a • (P₀ * T₁ᵀ)) := by
  rw [h.rim_right]
  intro u v
  have hh' := around (1 : SqR σ) S₁ᵀ Δ₀ u v (m := a * W (f u) (f v)) (by
    intro i j hi hj
    have hz : u = i := by by_contra he; exact hi (by rw [Matrix.one_apply,ite_eq_right he])
    exact hh.apply h g ha (.inl hz) (.inr hj) (.inr hj))
  rw [Matrix.one_mul,Id_size,mul_one,show rightSize S₁ᵀ v = E₁ v from
    (rim_size (M := M'ᵀ) (r := c') h.ri' v).trans (congrFun h.exposure_eq.symm _)] at hh'
  rw [Matrix.smul_apply,smul_eq_mul,mul_massAt,Matrix.submatrix_apply,id_eq]
  exact hh'.trans_eq (by ring)

theorem Facing.both : Controls (J₀ * Δ₀ * K₁) (a • (T₀ * W * T₁ᵀ)) := by
  rw [h.rim_left,Matrix.mul_assoc,h.rim_right,← Matrix.mul_assoc]
  intro u v
  have hh' := around R₀ S₁ᵀ Δ₀ u v (m := a * W (f u) (f v)) (by
    intro i j hi hj
    exact hh.apply h g ha (.inr hi) (.inr hj) (.inr hj))
  rw [rim_size h.ci,show rightSize S₁ᵀ v = E₁ v from
    (rim_size (M := M'ᵀ) (r := c') h.ri' v).trans (congrFun h.exposure_eq.symm _)] at hh'
  rw [Matrix.smul_apply,smul_eq_mul,massAt_pair]
  exact hh'.trans_eq (by ring)

end AH.Wick.Patch
