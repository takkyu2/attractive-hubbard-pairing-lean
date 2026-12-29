module

public import Pairing.PlateSafe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Losing at most one quarter of the mass to both pin requirements -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open QXY QXY.Dipole Plate
variable {n : ℕ} {a : Site n} {D : ℝ} {T : Rates η D}
  {L : Plan Prod.fst tip (Park.pins a) η J} {x : Ω → L.Out}

attribute [local instance] keys

open Risk
namespace Plan

theorem dot_bound {β : ℕ} (hβ : 5 ≤ β) : 2*tax β 0 ≤ 1/16 := by
  have ht : tax β 0 ≤ tax 5 0 :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_two_bound (Nat.mul_le_mul_right _ hβ))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [tax])

omit [Fintype J] in
theorem Offered.loss (hs : L.Offered μ x H) :
    μ (fun o => bit (¬L.goodPins H (L.before (x o)))) ≤ 1/8 := by
  let U := fun o => L.need H (L.before (x o))
  have he (o) : bit (¬L.goodPins H (L.before (x o))) ≤ bit (0 ∈ U o) + bit (a ∈ U o) := by
    by_cases ha : 0 ∈ U o
    · rw [bit_true ha]; exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
    by_cases hb : a ∈ U o
    · rw [bit_true hb]; exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    have hx : L.goodPins H (L.before (x o)) := by rintro (_|_); exact ha; exact hb
    rw [bit_false (not_not.mpr hx),bit_false ha,bit_false hb,add_zero]
  have hh (y) : μ (fun o => bit (y ∈ U o)) ≤ 1/16 :=
    (Thin.point hs (by decide) y).trans (dot_bound (by decide))
  refine (μ.mono he).trans ?_
  rw [μ.add]
  linarith only [hh 0,hh a]

theorem Samples.ready_pins (h : L.Samples μ x Z) (hz : 0 < Z)
    (hs : L.Offered μ x T.H) : μ (fun o => bit (¬L.pinned (L.index (x o)))) ≤ 1/4 :=
  (h.pins hz T.H).trans ((add_le_add hs.loss T.pins).trans (by norm_num))

end Plan
end AH.Label
