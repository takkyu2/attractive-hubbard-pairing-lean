module

public import Pairing.PlateTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Divergence on an arbitrary finite family of disjoint planes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

def lift (K : Type) (u : E → C) (z : K × E) : K × C := (z.1,u z.2)

def plane {M V : Type} (k : K) (f : K × V → M) := fun e => f (k,e)

theorem divergence (k : K) (t : K × E → ℤ) :
    plane k (Tie.div (lift K u) (lift K v) t) = Tie.div u v (plane k t) := by
  ext c
  simp only [plane,Tie.div,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  rw [sum_eq_single k]
  · simp [lift,Tie.point]
  · intro l _ hl
    simp [lift,Tie.point,hl]
  simp

theorem match_planes (t : K × E → ℤ) (d : K × C → ℝ) :
    bit (Tie.div (lift K u) (lift K v) t = d) =
      ∏ k, bit (Tie.div u v (plane k t) = plane k d) := by
  by_cases he : Tie.div (lift K u) (lift K v) t = d
  · rw [bit_true he]
    exact (prod_eq_one fun k _ => bit_true ((divergence k t).symm.trans
      (congrArg (plane k) he))).symm
  obtain ⟨⟨k,c⟩,hn⟩ := ne_iff.mp he
  rw [bit_false he]
  symm
  apply prod_eq_zero (mem_univ k)
  rw [← divergence]
  exact bit_false fun hi => hn (congrFun hi c)

omit [Fintype K] [Fintype E] in
def divide (N : K × E → ℕ) :
    Tie.Choices N ≃ (∀ k, Tie.Choices (plane k N)) where
  toFun w k e := w (k,e)
  invFun w e := w e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

end AH.Stack
