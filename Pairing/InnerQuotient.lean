module

public import Pairing.Comparisons
public import Pairing.TwoValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One color before squaring, with the full exterior kept fixed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace Clock

variable {ι τ σ : Type}
  {r c : ι → σ} {r' c' : τ → σ}
  {M M' : SqR σ} {b : ℝ}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype σ] [DecidableEq σ]

def exteriorLog (M : SqR σ) (r c : ι → σ) :=
  Real.log M.det - Real.log (M.submatrix r c).det

theorem Stable.one_color (h : Stable M M' r c r' c' b) (hm : M.det ≠ 0)
    (hc : (M.submatrix r c).det ≠ 0) (hd : (M'.submatrix r' c').det ≠ 0)
    {x ε : ℝ} (hh : |Real.log (M'.submatrix r' c').det - x| ≤ ε) :
    |Real.log M'.det - (x + exteriorLog M r c)| ≤ ε + 2 * (b * burden M r c) := by
  have he := h.2.1
  rw [Real.log_div (pow_ne_zero _ h.1) (pow_ne_zero _ hm),
      Real.log_div (pow_ne_zero _ hd) (pow_ne_zero _ hc)] at he
  simp only [Real.log_pow,Nat.cast_ofNat] at he
  unfold exteriorLog
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh]

theorem inserted_lower {u v : σ} {x ε : ℝ}
    (hm : M.det ≠ 0) (hc : (M.submatrix r c).det ≠ 0)
    (he : ε + 2 * (b * burden M r c) ≤ Real.log 2)
    (h : ∀ a : ℝ, 1/8 ≤ a → a ≤ 1 → Stable M (addLink M' u v a) r c r' c' b ∧
      ((addLink M' u v a).submatrix r' c').det ≠ 0 ∧
      |Real.log ((addLink M' u v a).submatrix r' c').det - (Real.log a + x)| ≤ ε) :
    M.det^2 * Real.exp (2*(x - Real.log (M.submatrix r c).det)) / 16 ≤
      M'.adjugate v u ^ 2 := by
  have hh := source_lower M' u v (x + exteriorLog M r c) (by
    intro a h₁ h₂
    obtain ⟨hs,hd,hl⟩ := h a h₁ h₂
    rw [← add_assoc]
    exact ⟨hs.1,(hs.one_color hm hc hd hl).trans he⟩)
  have hx : Real.exp (2 * Real.log M.det) = M.det^2 := by
    rw [← Real.log_abs,two_mul,Real.exp_add,← sq,Real.exp_log (abs_pos.mpr hm),sq_abs]
  rw [show 2 * (x + exteriorLog M r c) =
    2 * Real.log M.det + 2*(x - Real.log (M.submatrix r c).det) by unfold exteriorLog; ring,
    Real.exp_add,hx] at hh
  exact hh

end AH.Wick.Patch
