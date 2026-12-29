module

public import Pairing.StackSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The book of each plane includes the prices of the other closed sectors -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

variable {P : Book (lift K u) (lift K v) p J} {j : J}

variable {p₀ : Bool → C}

def rest (P : Book (lift K u) (lift K v) p J) (k : K) (j : J) :=
  ∏ l ∈ univ.erase k, block P j l (fun _ => 1)

omit [Fintype J] [Fintype K] in
theorem block_nn (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    {f : (E → ℤ) → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ block P j k f := sum_nonneg fun _ _ => mul_nonneg (Route.amount_nn ..) (hf _)

def focus (P : Book (lift K u) (lift K v) p J) (p₀ : Bool → C) (k : K) : Book u v p₀ J where
  N j := plane k (P.N j)
  D j := plane k (P.D j)
  fee j := P.fee j * rest P k j
  nn j := mul_nonneg (P.nn j) (prod_nonneg fun _ _ => block_nn P j _ (fun _ => zero_le_one))

omit [Fintype J] in
theorem isolate (P : Book (lift K u) (lift K v) p J) (j : J) (k : K) (f : (E → ℤ) → ℝ) :
    P.part none j (fun t => f (plane k t)) = rest P k j * block P j k f := by
  have hh := factor P j (fun l t => if l = k then f t else 1)
  simp only [prod_ite_eq',mem_univ,ite_true] at hh
  rw [hh,← prod_erase_mul _ _ (mem_univ k),rest]
  simp only [↓reduceIte]
  exact congrArg (· * block P j k f) (prod_congr rfl fun l hl => by simp [(mem_erase.mp hl).1])

theorem marginal (h : P.Observed μ idx curr Z) (p₀ : Bool → C) (k : K) :
    (focus P p₀ k).Observed μ idx (fun o => plane k (curr o)) Z := by
  intro f
  rw [h (fun j t => f j (plane k t)),Book.sum,Book.sum]
  refine sum_congr rfl fun j _ => ?_
  rw [isolate,Book.part,Book.due_base,← mul_assoc]
  rfl

end AH.Stack
