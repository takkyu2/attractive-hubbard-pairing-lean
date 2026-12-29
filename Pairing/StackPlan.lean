module

public import Pairing.StackCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar winding per layer for a single common assignment -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Stack Plate Risk QXY QXY.Dipole
variable {n : ℕ} {K : Type} [Fintype K] {k : K} {D : ℝ} {T : Rates η D}
  {p' : Bool → K × Site n}
  {L : Plan (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p' η J}
  {x : Ω → L.Out}

attribute [local instance] keys

namespace Plan.Samples

variable (h : L.Samples μ x Z) (hz : 0 < Z)
  (hc : L.room (D*T.H)) (hs : L.Layers μ x T.H)
include h hz hc hs

theorem stack :
    Supplied T L.book μ (fun o => L.index (x o)) (fun o => L.current (x o)) Z :=
  ⟨h.observed,hz,fun _ hf k e => hc.capacity hf (k,e),h.sliced hz hs⟩

theorem stack_wind (d : Bool) (v : L.Key → ℝ) :
    (Fintype.card K:ℝ) * (reward 8 / 32) ≤
      μ (fun o => (v (L.index (x o)) + ∑ k, transverse d k (L.current (x o)))^2) :=
  (h.stack hz hc hs).wind d v

theorem stack_score (d : Bool) (v : L.Key → ℝ) (W : Ω → ℝ) (δ : ℝ)
    (he : ∀ o, |W o - (v (L.index (x o)) + ∑ k, transverse d k (L.current (x o)))| ≤ δ) :
    (Fintype.card K:ℝ) * (reward 8 / 64) - δ^2 ≤ μ (fun o => (W o)^2) := by
  let U := fun o => v (L.index (x o)) + ∑ k, transverse d k (L.current (x o))
  have hp (o) : (U o)^2 ≤ 2*(W o)^2 + 2*δ^2 := by
    have hm : (W o - U o)^2 ≤ δ^2 := sq_le_sq.mpr ((he o).trans (le_abs_self _))
    nlinarith only [hm,sq_nonneg (2*W o - U o)]
  have hh := (h.stack_wind hz hc hs d v).trans (μ.mono hp)
  rw [μ.add,μ.scale,μ.const] at hh
  linarith only [hh]

end Plan.Samples
end AH.Label
