module

public import Pairing.ListBoth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding missing local certificates to the marks for failed supply -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ} {marks : Ω → Finset I}
  {L : Plan Link.src Link.dst (pins3 a b) η J} {x : Ω → L.Out}

omit [Fintype J] in
theorem Plan.mem_extra {L : Plan u v p η J} (o : L.Out) (H B : ℝ) (c : C)
    (he : c ∈ L.low B (L.index o)) (hx : c ∉ L.need H (L.before o)) : c ∈ L.extra H B o :=
  mem_sdiff.mpr ⟨he,hx⟩

def Sheltered (loc : I → Cell n) (cost : I → ℕ) (V : Finset I) (S : Finset (Cell n)) :=
  ∀ c ∈ S, ∃ i ∈ V, gap c (loc i) ≤ 3*cost i

def penny (K : ℕ) (q : ℝ) := toll (K+1) width (q^2)
def ticket (q : ℝ) := toll (7^4) spillSize (q^2)

theorem singles (n : ℕ) : Labels (id : Cell n → Cell n) (fun _ => 1) 1 := by
  refine ⟨fun _ => le_rfl,fun S _ _ => ?_⟩
  simp

omit [Fintype I] [Fintype J] in
theorem guarded (o : L.Out) (V : Finset I) (B : ℝ)
    (hc : Sheltered loc cost V (L.need H (L.before o))) :
    safeEdges Link.src Link.dst (Sum.elim loc id) (Sum.elim cost (fun _ => 1))
      (V.disjSum (L.extra H B o)) (L.roads B (L.index o)) := by
  have hu : Sheltered (Sum.elim loc id) (Sum.elim cost (fun _ => 1))
      (V.disjSum (L.extra H B o)) (L.low B (L.index o)) := by
    intro c he
    by_cases hx : c ∈ L.need H (L.before o)
    · obtain ⟨i,hi,hh⟩ := hc c hx
      exact ⟨.inl i,inl_mem_disjSum.mpr hi,hh⟩
    exact ⟨.inr c,inr_mem_disjSum.mpr (L.mem_extra o H B c he hx),by simp⟩
  intro e he
  have hh : Link.src e ∈ L.low B (L.index o) ∨ Link.dst e ∈ L.low B (L.index o) := by
    simp [Plan.roads,available] at he
    simp [Plan.low,short]
    exact or_iff_not_imp_left.mpr fun h => he (le_of_not_gt h)
  rcases hh with hh|hh
  · obtain ⟨i,hi,h⟩ := hu _ hh
    exact ⟨i,hi,Or.inl h⟩
  obtain ⟨i,hi,h⟩ := hu _ hh
  exact ⟨i,hi,Or.inr h⟩

end AH.Label
