module

public import Pairing.IslandRim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bind each exterior exposure to its unique coarse label -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}



def massAt (f : σ → Ω) (w : σ → ℝ) : Matrix σ Ω ℝ :=
  Matrix.of fun u x => if f u = x then w u else 0

omit [Fintype σ] [Fintype Ω] in
theorem massAt_nn {w : σ → ℝ} (hw : ∀ u, 0 ≤ w u) : Controls (massAt f w) (massAt f w) := by
  apply Controls.reflect
  intro u x
  simp only [massAt,Matrix.of_apply]
  split
  · exact hw _
  exact le_rfl

omit [Fintype σ] in
theorem massAt_mul {w : σ → ℝ} {B : Matrix Ω κ ℝ} (u : σ) (i : κ) :
    (massAt f w * B) u i = w u * B (f u) i := by
  simp [Matrix.mul_apply,massAt,ite_mul]

omit [Fintype σ] in
theorem mul_massAt {w : σ → ℝ} {B : Matrix κ Ω ℝ} (i : κ) (u : σ) :
    (B * (massAt f w)ᵀ) i u = B i (f u) * w u := by
  simp [Matrix.mul_apply,massAt,mul_ite]

omit [Fintype σ] in
theorem massAt_pair {w w' : σ → ℝ} (u v : σ) :
    (massAt f w * W * (massAt f w')ᵀ) u v = w u * W (f u) (f v) * w' v := by
  rw [mul_massAt,massAt_mul]

theorem Id_size [DecidableEq σ] (i : σ) : leftSize (1 : SqR σ) i = 1 := by
  simp [leftSize,Matrix.one_apply,apply_ite abs]

end AH.Wick.Patch
