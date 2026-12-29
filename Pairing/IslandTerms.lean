module

public import Pairing.IslandPad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lift the three small boundary terms to arbitrary probe pairs -/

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

local notation "W₀" => (Matrix.submatrix W f f)
local notation "L₀" => (Matrix.submatrix W id f)
local notation "P₀" => (Matrix.submatrix W f id)

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}

omit [DecidableEq σ] in
theorem Pad.bound_left {Q : SqR σ} (g : Profile W C)
    (hy : Pad f Y B) (ha : 0 ≤ a) (hh : 0 ≤ H)
    (h : Controls (Xᵀ * Q * Z) (H • W)) :
    Controls (Xᵀ * (Q * (a • (Z * L₀))) * Y) ((a*(H*B*C)) • W) := by
  have hf := (g.compose h (hy.right g) hh hy.cost).inflate ha
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul] at hf ⊢
  exact hf

omit [DecidableEq σ] in
theorem Pad.bound_right {Q : SqR σ} (g : Profile W C)
    (hx : Pad f X B) (ha : 0 ≤ a) (hh : 0 ≤ H)
    (h : Controls (Zᵀ * Q * Y) (H • W)) :
    Controls (Xᵀ * ((a • (P₀ * Zᵀ)) * Q) * Y) ((a*(B*H*C)) • W) := by
  have hf := (g.compose (hx.left g) h hx.cost hh).inflate ha
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul] at hf ⊢
  exact hf

omit [DecidableEq σ] in
theorem Pad.bound_both {Q Q' : SqR σ} {V : Matrix σ Ω ℝ} (g : Profile W C)
    (ha : 0 ≤ a) (hh : 0 ≤ H) (he : 0 ≤ E)
    (h : Controls (Xᵀ * Q * Z) (H • W)) (k : Controls (Vᵀ * Q' * Y) (E • W)) :
    Controls (Xᵀ * (Q * (a • (Z * W * Vᵀ)) * Q') * Y) ((a*(H*C*E*C)) • W) := by
  have hf := (g.compose (g.right h hh) k
    (mul_nonneg hh (zero_le_one.trans g.cost)) he).inflate ha
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul] at hf ⊢
  exact hf

end AH.Wick.Patch
