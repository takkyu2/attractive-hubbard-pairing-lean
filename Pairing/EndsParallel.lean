module

public import Pairing.EndsOutcome
public import Pairing.EndsPole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint row edits add even in the presence of long links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ ι τ : Type} {C D E F : Ends σ} {M N : SqR σ}
  {r c : ι → σ} {r' c' : τ → σ} {χ : σ → ℝ}
open Patch

variable {ξ ζ : Type} {u z : τ → σ} {v w : ξ → σ} {a b : ζ → σ}
  {M₁ M₂ M₃ : SqR σ} {χ₁ χ₂ χ₃ : σ → ℝ}

def unchangedOff (M N : SqR σ) (r : ι → σ) :=
  ∀ i, i ∉ Set.range r → ∀ j, M i j = N i j

theorem parallelogram (h : Apart r u)
    (h₁ : unchangedOff M M₁ r) (h₂ : unchangedOff M M₂ u)
    (h₃ : unchangedOff M₁ M₃ u) (h₄ : unchangedOff M₂ M₃ r) :
    M₃ = M₁ + M₂ - M := by
  ext i j
  rw [Matrix.sub_apply,Matrix.add_apply]
  by_cases hi : i ∈ Set.range r
  · obtain ⟨x,rfl⟩ := hi
    rw [← h₃ _ (h.second x),← h₂ _ (h.second x),add_sub_cancel_right]
  rw [← h₄ _ hi,← h₁ _ hi,add_sub_cancel_left]

theorem Tied.stable (g : Tied C D r c χ)
    (h : ∀ i, χ i = 0 → i ∈ Set.range r) (hm : unchangedOff M N r)
    (s : ℝ) : unchangedOff (C.put M s) (D.put N s) r := by
  intro i hi j
  rw [apply_port g.before,apply_port g.after,g.common _ _ (fun hz => hi (h i hz)),hm _ hi]

end Ends
end AH.Wick.Clock
