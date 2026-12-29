module

public import Pairing.IslandFace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing a probe without a factor for the number of vertices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

local notation "W₀" => (Matrix.submatrix W f f)
local notation "L₀" => (Matrix.submatrix W id f)
local notation "P₀" => (Matrix.submatrix W f id)

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}

structure Pad (f : σ → Ω) (X : Matrix σ Ω ℝ) (B : ℝ) : Prop where
  cost : 0 ≤ B
  nn : Controls X X
  atSite : ∀ i x, X i x ≠ 0 → f i = x
  bill : ∀ x, ∑ i, X i x ≤ B

omit [Fintype Ω] in
theorem Pad.rev (h : Pad f X B) : Controls Xᵀ Xᵀ :=
  fun i j => h.nn j i

theorem Pad.left (h : Pad f X B) (g : Profile W C) : Controls (Xᵀ * P₀) (B • W) := by
  refine (h.rev.mul (show Controls P₀ P₀ from fun i j => g.nn _ _)).mono ?_
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.bill i) (g.nn.pos _ _))
  rw [Finset.sum_mul]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  ·
    simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
    by_cases hz : X z i = 0
    · rw [hz,zero_mul,zero_mul]
    rw [h.atSite z i hz]

theorem Pad.right (h : Pad f X B) (g : Profile W C) : Controls (L₀ * X) (B • W) := by
  refine ((show Controls L₀ L₀ from fun i j => g.nn _ _).mul h.nn).mono ?_
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.bill j) (g.nn.pos _ _))
  rw [Finset.sum_mul]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  ·
    simp only [Matrix.submatrix_apply,id_eq]
    by_cases hz : X z j = 0
    · rw [hz,zero_mul,mul_zero]
    rw [h.atSite z j hz,mul_comm]

theorem Pad.pair (h : Pad f X B) (k : Pad f Y B) (g : Profile W C) :
    Controls (Xᵀ * W₀ * Y) ((B*B) • W) := by
  have hx : Controls (Xᵀ * W₀) (B • L₀) := fun i j => h.left g i (f j)
  apply (hx.mul k.nn).chain
  rw [Matrix.smul_mul,mul_smul]
  exact (k.right g).inflate h.cost

end AH.Wick.Patch
