module

public import Pairing.SliceVariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Individual changes of the normalized winding score suffice for all layers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label.Plan
open Function QXY.Ray Quotas Stack

variable {E C K J Ω : Type} [Fintype E] [Fintype C] [Fintype K] [Fintype J]
    {η Z B : ℝ} {u v : E → C} {p : Bool → K × C}
    {L : Plan (Stack.lift K u) (Stack.lift K v) p η J}
    {μ : Mean Ω} {x : Ω → L.Out}
attribute [local instance] keys

namespace Samples

variable [Fintype Ω]

theorem oscillation (h : L.Samples μ x Z) (hz : 0 < Z)
    (f : (E → ℤ) → ℝ) (W : Ω → ℝ) {H : ℝ}
    (hl : ∀ k, H ≤ μ (fun o => (L.noiseAt k f (x o))^2))
    (he : ∀ k o w, prob μ o ≠ 0 → prob μ w ≠ 0 → L.outside k (x o) = L.outside k (x w) →
      |W o - W w - ((∑ j, f (plane j (L.current (x o)))) -
        ∑ j, f (plane j (L.current (x w))))| ≤ B) :
    (Fintype.card K:ℝ)*(H/2 - 2*B^2) ≤ μ (fun o => (W o)^2) := by
  let X := fun k o => L.noiseAt k f (x o)
  let R := fun o => W o - ∑ j, X j o
  have hr (k : K) : ∃ g : L.Other → ℝ, ∀ o, prob μ o ≠ 0 →
      |R o - g (L.outside k (x o))| ≤ B := by
    refine representative (fun o => L.outside k (x o)) R (fun o w ho hw heq => ?_)
    have hh : L.index (x o) = L.index (x w) := congrArg Sigma.fst heq
    refine le_trans (le_of_eq (congrArg abs ?_)) (he k o w ho hw heq)
    simp only [R,X,noiseAt,noise,hh,sum_sub_distrib]
    ring
  choose g hg using hr
  have hs := independent_errors (X := X) (G := fun k o => g k (L.outside k (x o))) (R := R)
    (fun k l hne => Stack.orth h.observed hz hne f f)
    (fun k => h.outside_zero hz k f (g k)) hg hl
  simpa only [R,sub_add_cancel] using hs

end Samples

end AH.Label.Plan
