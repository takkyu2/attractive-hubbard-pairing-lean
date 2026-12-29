module

public import Pairing.AxisProject
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A lower bound for an observed physical score from pairwise displacement errors -/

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

theorem measured [Fintype Ω] {N : ℕ}
    (h : L.Samples μ x Z) (hz : 0 < Z)
    (hc : L.room (D*T.H)) (hs : L.Layers μ x T.H)
    (d : Bool) (A : L.Axis N (fun e => Assigned.seam d e.2))
    (hn : 0 < N) (R : ∀ o, L.I (x o).1 → ℤ)
    (hr : ∀ o, prob μ o ≠ 0 → A.short (x o) (R o))
    (W : Ω → ℝ)
    (he : ∀ o w, prob μ o ≠ 0 → prob μ w ≠ 0 → L.index (x o) = L.index (x w) →
      |W o - W w - (((∑ i, R o i : ℤ):ℝ)/N - ((∑ i, R w i : ℤ):ℝ)/N)| ≤ B) :
    (Fintype.card K:ℝ) * (reward 8 / 64) - B^2 ≤ μ (fun o => (W o)^2) := by
  obtain ⟨v,hv⟩ := h.lift_axis hz A hn R hr W he
  let U := fun o => v (L.index (x o)) + ∑ k, transverse d k (L.current (x o))
  have hp : μ (fun o => (U o)^2) ≤ μ (fun o => 2*(W o)^2 + 2*B^2) := by
    rw [← Quotas.integral,← Quotas.integral]
    refine sum_le_sum fun o _ => ?_
    by_cases ho : prob μ o = 0
    · simp [ho]
    apply mul_le_mul_of_nonneg_left _ (prob_nn _ _)
    have hw := hv o ho
    rw [Assigned.crossing_all] at hw
    have hm : (W o - U o)^2 ≤ B^2 := sq_le_sq.mpr (hw.trans (le_abs_self _))
    nlinarith only [hm,sq_nonneg (2*W o - U o)]
  rw [μ.add,μ.scale,μ.const] at hp
  linarith only [(h.stack_wind hz hc hs d v).trans hp]

end Plan.Samples
end AH.Label
