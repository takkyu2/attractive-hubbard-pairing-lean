module

public import Pairing.ListPlan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two closed marginals and domination at the two openings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

theorem original (L : Plan u v p η J) (F : L.In → ℝ) :
    L.full (fun o => F (L.before o)) = L.closed F := by
  refine sum_congr rfl fun j _ => congrArg (L.weight j * ·) ?_
  refine sum_congr rfl fun r _ => ?_
  simp only [before,← sum_mul,(L.terms j).retains]

theorem merge (L : Plan u v p η J) (s : Option Bool) (f : L.Key → (E → ℤ) → ℝ) :
    L.book.sum s f = ∑ j, L.weight j *
      ∑ a, sector u v p (L.d j) (L.P j) a s (f ⟨j,a⟩) := by
  simp only [Book.sum,Book.part,Book.due,book,Fintype.sum_sigma,sector,mul_assoc,mul_sum]

theorem projection (L : Plan u v p η J) (f : L.Key → (E → ℤ) → ℝ) :
    L.full (fun o => f (L.index o) (L.current o)) = L.book.sum none f := by
  rw [merge]
  refine sum_congr rfl fun j _ => congrArg (L.weight j * ·) ?_
  exact (collapse u v p (L.d j) (L.P j) (fun a t => f ⟨j,a⟩ t)).symm

theorem upper (L : Plan u v p η J) (z : Bool) :
    L.book.made L.pinned z ≤ L.openSum z := by
  rw [Book.made,merge]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((L.terms j).opened z) (L.nn j)

theorem Samples.observed (h : L.Samples μ x Z) :
    L.book.Observed μ (fun o => L.index (x o)) (fun o => L.current (x o)) Z :=
  fun f => (h (fun o => f (L.index o) (L.current o))).trans (L.projection f)

theorem Samples.ground (h : L.Samples μ x Z) (F : L.In → ℝ) :
    Z * μ (fun o => F (L.before (x o))) = L.closed F :=
  (h (fun o => F (L.before o))).trans (L.original F)

theorem Samples.base (h : L.Samples μ x Z) : L.closed (fun _ => 1) = Z := by
  rw [← h.ground,μ.const,mul_one]

end Plan
end AH.Label
