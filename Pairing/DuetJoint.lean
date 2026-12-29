module

public import Pairing.DuetCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mixed difference without any chosen chart on the exterior -/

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
local notation "Q₀" => (Matrix.map M⁻¹ abs)

variable (h : Detached M r c u z) (er : Chart (Sum.elim r u) v) (ec : Chart (Sum.elim c z) w)
    (hL : Cover M M₁ r c r' c' χ) (hR : Cover M M₂ u z u' z' ψ)
    (h₀ : (M.submatrix r c).det ≠ 0) (h₁ : (M₁.submatrix r' c').det ≠ 0)
    (g₀ : (M.submatrix u z).det ≠ 0) (g₁ : (M₂.submatrix u' z').det ≠ 0)

variable {a H D : ℝ} {l p l' p' : σ → ℝ}

local notation "F₀" => |Real.log (Matrix.det M₃^2) - Real.log (Matrix.det M₁^2) - Real.log (Matrix.det M₂^2) + Real.log (Matrix.det M^2)|

include h hL hR h₀ h₁ g₀ g₁

theorem Detached.mixed (hm : M.det ≠ 0) (H₃ : M₃ = M₁ + M₂ - M)
    (h₄ : Shade M M₁ r c r' c' l p a) (h₅ : Shade M M₂ u z u' z' l' p' a)
    (hl : ∀ i, 0 ≤ l i) (hp : ∀ i, 0 ≤ p i) (hl' : ∀ i, 0 ≤ l' i) (hp' : ∀ i, 0 ≤ p' i)
    (ha : 0 ≤ a) (hb : 2*(a*H) ≤ 1) (hd : 8*a*a*D*D ≤ 1)
    (ht : tension l p Q₀ ≤ H) (ht' : tension l' p' Q₀ ≤ H)
    (hc : tension l' p Q₀ ≤ D) (hc' : tension l p' Q₀ ≤ D) :
    F₀ ≤ 16*a*a*D*D := by
  obtain ⟨d,hd'⟩ := complete (h.rows.combine hL.ri hR.ri)
  obtain ⟨e,he⟩ := complete (h.cols.combine hL.ci hR.ci)
  have hr : Chart (Sum.elim r u) (d ∘ Sum.inr) := ⟨d,hd',fun _ => rfl⟩
  have hz : Chart (Sum.elim c z) (e ∘ Sum.inr) := ⟨e,he,fun _ => rfl⟩
  exact h.price hr hz hL hR h₀ h₁ g₀ g₁ hm H₃ h₄ h₅ hl hp hl' hp' ha hb hd ht ht' hc hc'

end AH.Wick.Patch
