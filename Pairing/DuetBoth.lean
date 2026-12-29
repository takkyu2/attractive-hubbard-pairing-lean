module

public import Pairing.DuetReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All four corner matrices have the same exterior -/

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
local notation "N₀" => (M.submatrix v w)

variable (h : Detached M r c u z) (er : Chart (Sum.elim r u) v) (ec : Chart (Sum.elim c z) w)
    (hL : Cover M M₁ r c r' c' χ) (hR : Cover M M₂ u z u' z' ψ)
    (h₀ : (M.submatrix r c).det ≠ 0) (h₁ : (M₁.submatrix r' c').det ≠ 0)
    (g₀ : (M.submatrix u z).det ≠ 0) (g₁ : (M₂.submatrix u' z').det ≠ 0)
local notation "s₀" => chamber M r c v w h₀
local notation "s₁" => chamber M₁ r' c' v w h₁
local notation "t₀" => chamber M u z v w g₀
local notation "t₁" => chamber M₂ u' z' v w g₁

include h er ec hL hR
omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in

theorem Detached.others (H : M₃ = M₁ + M₂ - M) :
    (s₁).realization t₀ N₀ M₁ ∧ (s₀).realization t₁ N₀ M₂ ∧ (s₁).realization t₁ N₀ M₃ := by
  have hl := hL.focused
  have hr := hR.focused
  refine ⟨?_,?_,?_⟩
  · exact ⟨_,_,(h.swap hL.rs hL.cs rfl rfl).glue
      (er.reuse hL.rs rfl h.rows hL.ri' hR.ri) (ec.reuse hL.cs rfl h.cols hL.ci' hR.ci)
      h₁ g₀ hl (local_id ..) (M₃ := M₁) (by abel)⟩
  · exact ⟨_,_,(h.swap rfl rfl hR.rs hR.cs).glue
      (er.reuse rfl hR.rs h.rows hL.ri hR.ri') (ec.reuse rfl hR.cs h.cols hL.ci hR.ci')
      h₀ g₁ (local_id ..) hr (M₃ := M₂) (by abel)⟩
  exact ⟨_,_,(h.swap hL.rs hL.cs hR.rs hR.cs).glue
    (er.reuse hL.rs hR.rs h.rows hL.ri' hR.ri') (ec.reuse hL.cs hR.cs h.cols hL.ci' hR.ci')
    h₁ g₁ hl hr H⟩

end AH.Wick.Patch
