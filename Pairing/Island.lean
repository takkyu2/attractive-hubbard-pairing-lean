module

public import Pairing.Beyond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior inverse extended by zero on the original two index sets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

def inlay (r c : ι → σ) (A : SqR ι) : SqR σ :=
  Matrix.of fun u v =>
    if i : u ∈ Set.range r then
      if j : v ∈ Set.range c then A (Classical.choose i) (Classical.choose j)
      else 0
    else 0

def shore (M : SqR σ) (r : ι → σ) : SqR σ :=
  Matrix.of fun u v => if u ∈ Set.range r then 0 else M u v

def island [DecidableEq ι] (M : SqR σ) (r c : ι → σ) :=
  inlay c r (M.submatrix r c)⁻¹

variable {A : SqR ι} {u z : σ}

omit [Fintype σ] in
theorem inlay_row (hu : u ∉ Set.range r) : inlay r c A u z = 0 := by
  rw [inlay,Matrix.of_apply,dite_eq_right hu]

omit [Fintype σ] in
theorem inlay_col (hz : z ∉ Set.range c) : inlay r c A u z = 0 := by
  simp only [inlay,Matrix.of_apply,dite_eq_right hz]
  split <;> rfl

omit [Fintype σ] in
theorem inlay_at (hr : Function.Injective r) (hc : Function.Injective c)
    (A : SqR ι) (i j : ι) : inlay r c A (r i) (c j) = A i j := by
  have hi : r i ∈ Set.range r := ⟨_,rfl⟩
  have hj : c j ∈ Set.range c := ⟨_,rfl⟩
  simp only [inlay,Matrix.of_apply,dite_eq_left hi,dite_eq_left hj,
    hr (Classical.choose_spec hi),hc (Classical.choose_spec hj)]

theorem inlay_left (hr : Function.Injective r) (hc : Function.Injective c)
    (A : SqR ι) (M : SqR σ) (i : ι) (z : σ) :
    (inlay r c A * M) (r i) z = ∑ j, A i j * M (c j) z := by
  rw [Matrix.mul_apply,eq_comm]
  exact Fintype.sum_of_injective c hc _ _
    (fun v hv => by rw [inlay_col hv,zero_mul]) (fun j => by rw [inlay_at hr hc])

theorem inlay_right (hr : Function.Injective r) (hc : Function.Injective c)
    (A : SqR ι) (M : SqR σ) (z : σ) (i : ι) :
    (M * inlay r c A) z (c i) = ∑ j, M z (r j) * A j i := by
  rw [Matrix.mul_apply,eq_comm]
  exact Fintype.sum_of_injective r hr _ _
    (fun v hv => by rw [inlay_row hv,mul_zero]) (fun j => by rw [inlay_at hr hc])

end AH.Wick.Patch
