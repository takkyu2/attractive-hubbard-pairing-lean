module

public import Pairing.StackPull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No global regularity event is required across the planes -/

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

namespace Plan

omit [Fintype J] in
theorem slice_cover (T : Rates η D) (k : K) (o : L.Out) :
    Park.ends ((T.dial (plane k (L.book.N (L.index o)))).tailSet (plane k (L.current o))) ⊆
      Park.cloud 2 (Park.cloud 2 (sliceAt k (L.low T.B (L.index o)))) ∪
      Park.ends (L.scarce T k o) := by
  intro y hy
  obtain ⟨e,he,hd⟩ := Park.ends_mem.mp hy
  by_cases hv : (k,e) ∈ L.roads T.B (L.index o)
  · exact mem_union.mpr (.inr (Park.ends_mem.mpr ⟨e,
      slice_iff.mpr (mem_filter.mpr ⟨hv,(mem_filter.mp he).2⟩),hd⟩))
  have h₁ : e.1 ∈ sliceAt k (L.low T.B (L.index o)) ∨
      tip e ∈ sliceAt k (L.low T.B (L.index o)) := by
    rw [slice_iff,slice_iff]
    apply or_iff_not_imp_left.mpr
    intro h
    have hb : T.B ≤ stock (L.index o).2 (k,e.1) :=
      le_of_not_gt fun ht => h (mem_filter.mpr ⟨mem_univ _,ht⟩)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun ht =>
      hv (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩
  have h₂ : e.1 ∈ Park.cloud 2 (sliceAt k (L.low T.B (L.index o))) :=
    h₁.elim (fun h => Park.sub_cloud _ h) (fun h => Park.cloud_near h (dist_tip e))
  refine mem_union.mpr (.inl (Park.cloud_near h₂ ?_))
  rcases hd with rfl|rfl
  · exact (QXY.Dipole.ends e).1
  exact (QXY.Dipole.ends e).2

def Layers (L : Plan (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p' η J)
    (μ : Mean Ω) (x : Ω → L.Out) (H : ℝ) :=
  ∀ k, Thin μ starting (fun o => sliceAt k (L.need H (L.before (x o))))

theorem Samples.sliced (h : L.Samples μ x Z) (hz : 0 < Z)
    (hs : L.Layers μ x T.H) (k : K) :
    Park.Safe μ (fun o => T.dial (plane k (L.book.N (L.index (x o)))))
      (fun o => plane k (L.current (x o))) := by
  have hc : Thin μ cells (fun o => sliceAt k (L.low T.B (L.index (x o)))) := by
    apply ((hs k).union (h.slice_extra hz T k)).down
    intro o c hlow
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn =>
      slice_iff.mpr (L.mem_extra _ _ _ _ (slice_iff.mp hlow) (mt slice_iff.mpr hn)))
  have hu : Thin μ star (fun o => Park.cloud 2 (Park.cloud 2
      (sliceAt k (L.low T.B (L.index (x o)))))) :=
    (hc.cloud (m := 2) (by decide)).cloud (by decide)
  exact (hu.union (h.slice_tail hz T k)).down fun o => slice_cover T k (x o)

end Plan
end AH.Label
