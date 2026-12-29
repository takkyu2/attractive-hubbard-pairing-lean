module

public import Pairing.DuetBoth
public import Pairing.DuetLoad
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The separated mixed difference in the original coordinates -/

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
local notation "Q₁" => (Matrix.submatrix Q₀ w v)

variable (h : Detached M r c u z) (er : Chart (Sum.elim r u) v) (ec : Chart (Sum.elim c z) w)
    (hL : Cover M M₁ r c r' c' χ) (hR : Cover M M₂ u z u' z' ψ)
    (h₀ : (M.submatrix r c).det ≠ 0) (h₁ : (M₁.submatrix r' c').det ≠ 0)
    (g₀ : (M.submatrix u z).det ≠ 0) (g₁ : (M₂.submatrix u' z').det ≠ 0)

variable {a H D : ℝ} {l p l' p' : σ → ℝ}

local notation "F₀" => |Real.log (Matrix.det M₃^2) - Real.log (Matrix.det M₁^2) - Real.log (Matrix.det M₂^2) + Real.log (Matrix.det M^2)|

omit [DecidableEq κ] in
theorem tension_nonneg {Q : SqR κ} {l p : κ → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hp : ∀ i, 0 ≤ p i) (hq : Controls Q Q) : 0 ≤ tension l p Q :=
  sum_nonneg fun i _ => mul_nonneg (hl _) (sum_nonneg fun j _ => mul_nonneg (hp _) (hq.pos j i))

include h er ec hL hR h₀ h₁ g₀ g₁

theorem Detached.price (hm : M.det ≠ 0) (H₃ : M₃ = M₁ + M₂ - M)
    (h₄ : Shade M M₁ r c r' c' l p a) (h₅ : Shade M M₂ u z u' z' l' p' a)
    (hl : ∀ i, 0 ≤ l i) (hp : ∀ i, 0 ≤ p i) (hl' : ∀ i, 0 ≤ l' i) (hp' : ∀ i, 0 ≤ p' i)
    (ha : 0 ≤ a) (hb : 2*(a*H) ≤ 1) (hd : 8*a*a*D*D ≤ 1)
    (ht : tension l p Q₀ ≤ H) (ht' : tension l' p' Q₀ ≤ H)
    (hc : tension l' p Q₀ ≤ D) (hc' : tension l p' Q₀ ≤ D) :
    F₀ ≤ 16*a*a*D*D := by
  obtain ⟨hx,hq⟩ := h.original er ec h₀ g₀ hm
  obtain ⟨hy,hy',hz⟩ := h.others er ec hL hR h₀ h₁ g₀ g₁ H₃
  have hs : Controls Q₀ Q₀ := Controls.reflect fun _ _ => abs_nonneg _
  have hs' : Controls Q₁ Q₁ := fun _ _ => hs _ _
  have hh := (tension_restrict er.inj ec.inj hs hl hp).trans ht
  have hh' := (tension_restrict er.inj ec.inj hs hl' hp').trans ht'
  have hv := (tension_restrict er.inj ec.inj hs hl' hp).trans hc
  have hv' := (tension_restrict er.inj ec.inj hs hl hp').trans hc'
  have hq₀ : 0 ≤ tension (l' ∘ v) (p ∘ w) Q₁ :=
    tension_nonneg (fun _ => hl' _) (fun _ => hp _) hs'
  have hq₁ : 0 ≤ tension (l ∘ v) (p' ∘ w) Q₁ :=
    tension_nonneg (fun _ => hl _) (fun _ => hp' _) hs'
  have hq₂ := hq₀.trans hv
  have he := Satellite.mixed_ratio hx hy hy' hz hm hq
    (h₄ v w er.left_out ec.left_out) (le_trans (by gcongr) hb)
    (h₅ v w er.right_out ec.right_out) (le_trans (by gcongr) hb) (le_trans (by gcongr) hd)
  exact he.2.2.2.trans (by gcongr)

end AH.Wick.Patch
