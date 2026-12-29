module

public import Pairing.BgRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Partial admissible paths are sufficient for single and mixed differences -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function

variable {I A X E : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype E]
  {a : I × I → ℝ} {U : Finset I → ℝ} {S R T : Finset I}
  {i j : I} {W : I → A → X → ℝ} {G : Graph I A X E}
  {V : (I → A) → (I → X) → Finset I → ℝ}
  {l : I → A} {f : I → X}

namespace Background
variable (D : Background I A X) {e : E} {y y' : A} {x x' : X}
  {h : ℝ} {M : ℕ}

def inside (G : Graph I A X E) (W : I → A → X → ℝ) (l : I → A)
    (f : I → X) (S : Finset I) :=
  (∀ i ∈ S, W i (l i) (f i) ≠ 0) ∧
  ∀ e, G.left e ∈ S → G.right e ∈ S → G.value l f e ≠ 0

omit [Fintype A] [Fintype X]

theorem on_site (hh : (D.graph G).factor l f ≠ 0) :
    inside G W l f (active (D.row G W) l f) :=
  ⟨fun _ hi => (D.live (mem_filter.mp hi).2).2.1,
    fun _ hi hj => D.pair hh (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩

omit [Fintype I] [Fintype E] in
theorem inside.sub (hh : inside G W l f S) (hr : R ⊆ S) : inside G W l f R :=
  ⟨fun i hi => hh.1 i (hr hi),fun e hi hj => hh.2 e (hr hi) (hr hj)⟩

end Background
end AH.Roll
