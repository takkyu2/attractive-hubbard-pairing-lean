module

public import Pairing.DuetGlue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior inverse on the specified joint complement -/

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
local notation "e₁" => Chart (Sum.elim r u) v
local notation "e₂" => Chart (Sum.elim c z) w
local notation "N₀" => (M.submatrix v w)
local notation "Q₀" => (Matrix.map M⁻¹ abs)
local notation "Q₁" => (Matrix.submatrix Q₀ w v)

theorem Satellite.chosen {s t : Satellite κ} {D : SqR κ}
    {p q : ((s.idx ⊕ t.idx) ⊕ κ) ≃ σ}
    (h : M.submatrix p q = s.join t D) (hm : M.det ≠ 0) :
    M⁻¹.submatrix (q ∘ Sum.inr) (p ∘ Sum.inr) = (s.pool t D)⁻¹ := by
  have he : (doubleCore s t).det = s.weight*t.weight := Matrix.det_fromBlocks_zero₂₁ ..
  rw [change_exterior (doubleCore s t) (send s t) (receive s t) D M p q h
    (by rw [he]; exact mul_ne_zero s.regular t.regular) hm,reduced,combine,← sub_sub,pool]

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem local_id (M : SqR σ) (r c : ι → σ) : localized M M r c :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Detached.original (h : Detached M r c u z) (er : e₁) (ec : e₂)
    (h₁ : (M.submatrix r c).det ≠ 0) (h₂ : (M.submatrix u z).det ≠ 0)
    (hm : M.det ≠ 0) :
    let s := chamber M r c v w h₁
    let t := chamber M u z v w h₂
    s.realization t N₀ M ∧ Controls (s.pool t N₀)⁻¹ Q₁ := by
  have hg := h.glue er ec h₁ h₂ (local_id ..) (local_id ..) (M₃ := M) (by abel)
  have hi := Satellite.chosen (s := chamber M r c v w h₁) (t := chamber M u z v w h₂)
    (p := er.equiv) (q := ec.equiv) hg hm
  change M⁻¹.submatrix (ec.equiv ∘ Sum.inr) (er.equiv ∘ Sum.inr) = _ at hi
  rw [er.outer_eq,ec.outer_eq] at hi
  refine ⟨⟨er.equiv,ec.equiv,hg⟩,?_⟩
  rw [← hi]
  exact fun _ _ => le_rfl

end AH.Wick.Patch
