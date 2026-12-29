module

public import Pairing.DuetShade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every smaller complement inherits the boundary majorant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι ι' τ τ' κ σ : Type}
  {r c : ι → σ} {r' c' : ι' → σ} {u z : τ → σ} {u' z' : τ' → σ}
  {v w : κ → σ} {M M₁ M₂ M₃ : SqR σ} {χ ψ : σ → ℝ}

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype ι'] [DecidableEq ι'] [Fintype τ'] [DecidableEq τ']
  [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

variable {α Ω : Type} [Fintype α] [Fintype Ω]
  {l p : α → σ → ℝ} {a b C : ℝ} {W : SqR Ω} {f : σ → Ω} {e : α → Ω}

omit [DecidableEq σ] in
theorem Cover.shade (h : Cover M M₁ r c r' c' χ)
    (h₁ : (M.submatrix r c).det ≠ 0) (h₂ : (M₁.submatrix r' c').det ≠ 0)
    (g : Profile W C) (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (hr : Tagged M r c f e l) (hc : Tagged Mᵀ c r f e p)
    (hg : Located M M₁ r c r' c' χ f W a)
    (hb : ∀ z, rowBill (wall M M₁ χ) f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hw : ∀ x y, W x y ≤ 1) :
    Shade M M₁ r c r' c' (across l) (across p) (a*b*C) := by
  obtain ⟨d,hd⟩ := complete h.ri
  obtain ⟨u,hu⟩ := complete h.ci
  have er : Chart r (d ∘ Sum.inr) := ⟨d,hd,fun _ => rfl⟩
  have ec : Chart c (u ∘ Sum.inr) := ⟨u,hu,fun _ => rfl⟩
  have hx := h.local_load h₁ h₂ g hl hp hr hc hg hb ha hb' er ec
  have hC := g.cost
  have hy := hx.mono (coat_le_veil hl hp hw (by positivity) _ _ e)
  intro κ v w hv hw i j
  obtain ⟨s,hs⟩ := er.into (hv i)
  obtain ⟨t,ht⟩ := ec.into (hw j)
  have hz := hy s t
  simp only [Matrix.sub_apply,load,Matrix.mul_apply,Matrix.submatrix_apply,
    veil,Matrix.of_apply,Function.comp_apply] at hz ⊢
  simp only [Function.comp_apply] at hs ht
  rwa [← hs,← ht]

end AH.Wick.Patch
