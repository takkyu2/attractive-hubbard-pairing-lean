module

public import Pairing.PlateDial
public import Pairing.PlateVolume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The dual endpoints of an ineligible edge are close to an uncertified site -/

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

omit [Fintype J] in
theorem thin_cover (T : Rates η D) (o : L.Out) :
    Park.ends ((T.dial (L.book.N (L.index o))).tailSet (L.current o)) ⊆
      Park.cloud 2 (Park.cloud 2 (L.low T.B (L.index o))) ∪
      Park.ends (starved Prod.fst tip (L.index o).2 T.B (1000000*T.h+T.h) T.R (L.current o)) := by
  intro y hy
  obtain ⟨e,he,hd⟩ := Park.ends_mem.mp hy
  by_cases hv : e ∈ L.roads T.B (L.index o)
  · exact mem_union.mpr (.inr (Park.ends_mem.mpr ⟨e,
      mem_filter.mpr ⟨hv,(mem_filter.mp he).2⟩,hd⟩))
  have h₁ : e.1 ∈ L.low T.B (L.index o) ∨ tip e ∈ L.low T.B (L.index o) := by
    simp [roads,available] at hv
    simp [low,short]
    exact or_iff_not_imp_left.mpr fun h => hv (le_of_not_gt h)
  have h₂ : e.1 ∈ Park.cloud 2 (L.low T.B (L.index o)) :=
    h₁.elim (fun h => Park.sub_cloud _ h) (fun h => Park.cloud_near h (dist_tip e))
  refine mem_union.mpr (.inl (Park.cloud_near h₂ ?_))
  rcases hd with rfl|rfl
  · exact (QXY.Dipole.ends e).1
  exact (QXY.Dipole.ends e).2

def Offered (L : Plan Prod.fst tip (Park.pins a) η J) (μ : Mean Ω)
    (x : Ω → L.Out) (H : ℝ) := Thin μ starting (fun o => L.need H (L.before (x o)))

theorem Samples.dual (h : L.Samples μ x Z) (hz : 0 < Z)
    (hs : L.Offered μ x T.H) :
    Park.Safe μ (fun o => T.dial (L.book.N (L.index (x o)))) (fun o => L.current (x o)) := by
  have he : Thin μ starting (fun o => L.extra T.H T.B (x o)) :=
    thin_of_subsets (Real.exp_pos _).le T.surplus (h.extra hz T.H T.B)
  have hc : Thin μ cells (fun o => L.low T.B (L.index (x o))) := by
    apply (Thin.union hs he).down
    intro o c hlow
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => L.mem_extra _ _ _ _ hlow hn)
  have hg : Sparse μ (2*Low.price η T.B ((T.R:ℝ)+((1000000*T.h+T.h:ℕ):ℝ)))
      (fun o => starved Prod.fst tip (L.index (x o)).2 T.B (1000000*T.h+T.h) T.R
        (L.current (x o))) := h.tail hz _ _ _
  have hv := hg.thin (mul_nonneg (by norm_num) (Real.exp_pos _).le) T.eligible
  have hu : Thin μ star (fun o => Park.cloud 2 (Park.cloud 2 (L.low T.B (L.index (x o))))) :=
    (hc.cloud (m := 2) (by decide)).cloud (by decide)
  exact (hu.union hv).down fun o => thin_cover T (x o)

end Plan
end AH.Label
