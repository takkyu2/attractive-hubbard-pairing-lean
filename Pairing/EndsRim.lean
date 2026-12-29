module

public import Pairing.EndsTied
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring the contact and buffer hypotheses across internal and external links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ ι τ : Type} {C D E F : Ends σ} {M N : SqR σ}
  {r c : ι → σ} {r' c' : τ → σ} {χ : σ → ℝ}
open Patch

open Sweep.Beacon
variable {Ω α : Type} {f : σ → Ω} {d : Ω → Ω → ℕ} {e : α → Ω} {l : α → σ → ℝ}

def sameRim (M N : SqR σ) (r c : ι → σ) :=
  ∀ i j, i ∉ Set.range r → j ∈ Set.range c → N i j = M i j

theorem Tied.front (h : Tied C D r c χ) (M : SqR σ) (s : ℝ) :
    sameRim M (C.put M s) r c := fun _ _ hi hj => h.incoming hi hj M s

theorem Tied.back (h : Tied C D r c χ) (M : SqR σ) (s : ℝ) :
    sameRim Mᵀ (C.put M s)ᵀ c r := fun _ _ hi hj => h.outgoing hj hi M s

variable [Fintype ι]

theorem sameRim.rims [DecidableEq σ] (h : sameRim M N r c) : rim N r c = rim M r c := by
  ext i j
  rw [rim,rim,Matrix.of_apply,Matrix.of_apply,shore,shore,Matrix.of_apply,Matrix.of_apply]
  split
  next hj =>
    split
    · rfl
    next hi => exact h _ _ hi hj
  rfl

theorem sameRim.buffer [DecidableEq σ] (h : sameRim M N r c)
    (hb : Buffered M r c χ f d) : Buffered N r c χ f d := by
  unfold Buffered
  rw [h.rims]
  exact hb

theorem sameRim.exposed (h : sameRim M N r c) : exposure N r c = exposure M r c := by
  funext i
  rw [exposure,exposure]
  split
  · rfl
  next hi => exact sum_congr rfl fun j _ => congrArg abs (h _ _ hi ⟨j,rfl⟩)

theorem sameRim.tags (h : sameRim M N r c)
    (hb : Tagged M r c f e l) : Tagged N r c f e l := by
  unfold Tagged
  rw [h.exposed]
  exact hb

end Ends
end AH.Wick.Clock
