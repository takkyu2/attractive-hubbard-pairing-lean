module

public import Pairing.LensRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single rejected recorded test already pays for the discarded neighbourhood -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ Δ R : Type} {μ : Mean Ω} {ν : Mean Λ} {η : Mean Δ}
    {ρ : C → C → ℕ} {X : Ω → Finset C} {Y : Λ → Finset C} {Z : Δ → Finset C}
    {f : Ω → Λ} {p : ℝ}

namespace Lens
variable [Fintype C] [Fintype R] {g : R → R → ℕ} {loc : R → C} {S : Finset R}
    {K k m : ℕ} [NeZero m] {v : Ω → R × R → ℝ} {o : Ω} {x : C} {i j : R}
    {a : R × R → Fin m}

theorem paid_rejection (hi : i ∈ S) (hx : ρ (loc i) x ≤ K)
    (hy : ¬v o (i,j) ≤ Gate.tick (a (i,j))) :
    x ∈ impact ρ g loc S K k p v (o,a) := by
  have h₁ : 1 ≤ Gate.tick (a (i,j)) := (Gate.tick_range _).1
  refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(i,j),hi,?_,?_⟩)
  · exact (by norm_num : (1:ℝ)/2 ≤ 1).trans (h₁.trans (lt_of_not_ge hy).le)
  exact hx.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Lens

end AH.Veil
