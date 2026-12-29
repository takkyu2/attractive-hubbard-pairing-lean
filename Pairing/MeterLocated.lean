module

public import Pairing.MeterUnder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same interior estimates give the Schur bound and determinant comparison -/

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
local notation "F₀" => (wall M M' χ)

local notation "R₀" => rim M r c
local notation "S₁" => rim M'ᵀ c' r'

omit [Fintype Ω] [Fintype σ] in
theorem Bank.located (h : Cover M M' r c r' c' χ)
    (hb : Bank M M' r c r' c' χ f W a) :
    Located M M' r c r' c' χ f W a := by
  intro u hu v hv x y i j hx hy hz
  have h₁ : R₀ u (c x) ≠ 0 := by
    rw [rim,Matrix.of_apply,ite_eq_left (show c x ∈ Set.range c from ⟨_,rfl⟩),
      shore,Matrix.of_apply,ite_eq_right hu]
    exact hx
  have h₂ : S₁ v (r' y) ≠ 0 := by
    rw [rim,Matrix.of_apply,ite_eq_left (show r' y ∈ Set.range r' from ⟨_,rfl⟩),
      shore,Matrix.of_apply,ite_eq_right (show v ∉ Set.range c' by rw [← h.cs]; exact hv)]
    exact hy
  have h₃ := (hb u v (c x) (r' y) ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨.inr h₁,.inr h₂,.inl h₁⟩).2.2 _ _ hz
  rw [island,island,inlay_at h.ci h.ri,inlay_at h.ci' h.ri'] at h₃
  exact h₃

theorem Bank.compare (h : Cover M M' r c r' c' χ)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
    (hm : M.det ≠ 0) (g : Profile W C) (he : Function.Injective e)
    (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (hr : Tagged M r c f e l) (hc : Tagged Mᵀ c r f e p)
    (hk : Bank M M' r c r' c' χ f W a) (hb : ∀ z, rowBill F₀ f z ≤ b)
    (ha₀ : 0 ≤ a) (hb' : 0 ≤ b) (hh : 0 ≤ H)
    (ht : ∀ x y, tension (l y) (p x) (M⁻¹.map abs) ≤ H * W (e x) (e y))
    (hs : 2*(bankPrice a b C*H*C^2) ≤ 1) :
    Comparison M M' r c r' c' l p (Matrix.submatrix W e e) (a*b*C) H C := by
  refine h.compare_all ha ha' hm g he hl hp hr hc (hk.located h) hb ha₀ hb' hh ht ?_
  have hu : a*b*C ≤ bankPrice a b C := le_add_of_nonneg_left (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hh) (sq_nonneg _)) (by norm_num)) hs

end AH.Wick.Patch
