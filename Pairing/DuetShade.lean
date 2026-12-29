module

public import Pairing.DuetFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A rank-one majorant tested only on exterior rows and columns -/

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

def Shade (M M₁ : SqR σ) (r c : ι → σ) (r' c' : ι' → σ) (l p : σ → ℝ) (a : ℝ) :=
  ∀ {κ : Type} (v w : κ → σ), (∀ i, v i ∉ Set.range r) → (∀ j, w j ∉ Set.range c) →
    Controls (load (M.submatrix r c) (M.submatrix r w) (M.submatrix v c) -
      load (M₁.submatrix r' c') (M₁.submatrix r' w) (M₁.submatrix v c'))
      (veil (l ∘ v) (p ∘ w) a)

variable {α Ω : Type} [Fintype α] [Fintype Ω]
  {l p : α → σ → ℝ} {a b C : ℝ} {W : SqR Ω} {f : σ → Ω} {e : α → Ω}

def across (l : α → σ → ℝ) (i : σ) := ∑ x, l x i

omit [Fintype Ω] [Fintype σ] [DecidableEq σ] in
theorem across_pos (hl : ∀ x i, 0 ≤ l x i) (i : σ) : 0 ≤ across l i :=
  sum_nonneg (fun _ _ => hl _ _)

omit [Fintype Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
theorem coat_le_veil (hl : ∀ x i, 0 ≤ l x i) (hp : ∀ x i, 0 ≤ p x i)
    (hw : ∀ x y, W x y ≤ 1) (ha : 0 ≤ a) (v w : κ → σ) (e : α → Ω) (i j : κ) :
    coat (Matrix.of fun i x => l x (v i)) (W.submatrix e e)
      (Matrix.of fun y j => p y (w j)) a i j ≤
    veil (across l ∘ v) (across p ∘ w) a i j := by
  simp only [coat,veil,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.submatrix_apply,Matrix.of_apply,Function.comp_apply]
  conv_rhs => rw [mul_assoc a,across,across,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hl _ _) (hw _ _)) (hp _ _)) ha

end AH.Wick.Patch
