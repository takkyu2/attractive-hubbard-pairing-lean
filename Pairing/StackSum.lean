module

public import Pairing.StackForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Factor the unnormalized current sum without dividing by a possibly zero mass -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

variable {P : Book (lift K u) (lift K v) p J} {j : J}

def weighted (u v : E → C) (N : E → ℕ) (d : C → ℝ) (f : (E → ℤ) → ℝ) :=
  ∑ t ∈ Route.sector u v N d, Route.amount N t * f t

omit [Fintype J] [Fintype K] in
theorem express (u v : E → C) (N : E → ℕ) (d : C → ℝ) (f : (E → ℤ) → ℝ) :
    weighted u v N d f = ∑ w : Tie.Choices N,
      bit (Tie.div u v (Tie.flow N w) = d) * f (Tie.flow N w) := by
  rw [Tie.collect N (fun t => bit (Tie.div u v t = d)*f t),weighted,Route.sector,sum_filter]
  exact sum_congr rfl fun t _ => by split_ifs with h <;> simp [Route.amount,bit,h]

def block (P : Book (lift K u) (lift K v) p J) (j : J) (k : K) :=
  weighted u v (plane k (P.N j)) (plane k (P.D j))

omit [Fintype J] in
theorem factor (P : Book (lift K u) (lift K v) p J) (j : J) (f : K → (E → ℤ) → ℝ) :
    P.part none j (fun t => ∏ k, f k (plane k t)) = ∏ k, block P j k (f k) := by
  rw [Book.part,P.due_base]
  change weighted (lift K u) (lift K v) (P.N j) (P.D j) (fun t => ∏ k, f k (plane k t)) = _
  simp only [block,express]
  rw [Fintype.prod_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (divide (P.N j)) (fun w =>
    ∏ k, bit (Tie.div u v (Tie.flow (plane k (P.N j)) (w k)) = plane k (P.D j)) *
      f k (Tie.flow (plane k (P.N j)) (w k))))
  refine sum_congr (by congr 1; exact Subsingleton.elim _ _) fun w _ => ?_
  rw [match_planes,← prod_mul_distrib]
  rfl

end AH.Stack
