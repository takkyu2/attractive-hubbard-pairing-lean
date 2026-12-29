module

public import Pairing.BundleTiling
public import Pairing.Labeled

/-! # A crossing of the combined catalog is a crossing of one local catalog -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {n : ℕ} {T : Record X (side n)} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth (side n) (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => row A

open Beacon Wick.Patch GibbsTrace
variable [Fintype C] [∀ c, Fintype (σ c)] {m k a L : ℕ} {S B : C → Finset (Label m X)}
    {i : I}
local notation "M₀" => spacetime δ t U μ β i T
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜

omit [Fintype C] in
theorem boundary_sum {U J : Type} [Fintype J]
    {p q : J → U} {f g : ∀ c, σ c → U} {M : SqR U} {z : U}
    (hp : ∀ v, v ∈ Set.range p ↔ ∃ c, v ∈ Set.range (f c))
    (hq : ∀ v, v ∈ Set.range q ↔ ∃ c, v ∈ Set.range (g c))
    (hz : exposure M p q z ≠ 0) :
    ∃ c, exposure M (f c) (g c) z ≠ 0 := by
  have hn : z ∉ Set.range p := fun h => hz (ite_eq_left h)
  rw [exposure,ite_eq_right hn] at hz
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨c,i,hi⟩ := (hq _).mp ⟨j,rfl⟩
  have hm : z ∉ Set.range (f c) := fun h => hn ((hp z).mpr ⟨c,h⟩)
  refine ⟨c,?_⟩
  rw [exposure,ite_eq_right hm]
  exact ne_of_gt (sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,by
    rw [hi]
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)⟩)

theorem perimeter_subset (h : ∀ c, perimeter m k M₀ (origin Λ (A c)) (position Λ (A c)) ⊆ B c) :
    perimeter m k M₀ r₁ c₁ ⊆ univ.biUnion B := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rcases (mem_filter.mp hu).2 with hh|hh
  · obtain ⟨c,hc⟩ := boundary_sum (σ := fun c => Labels Λ (A c))
      (f := fun c => origin Λ (A c)) (g := fun c => position Λ (A c))
      (fun _ => Bundle.rows) (fun _ => columns) hh
    exact mem_biUnion.mpr ⟨c,mem_univ _,h c (mem_image.mpr
      ⟨u,mem_filter.mpr ⟨mem_univ _,.inl hc⟩,rfl⟩)⟩
  obtain ⟨c,hc⟩ := boundary_sum (σ := fun c => Labels Λ (A c))
    (f := fun c => position Λ (A c)) (g := fun c => origin Λ (A c))
    (fun _ => columns) (fun _ => Bundle.rows) hh
  exact mem_biUnion.mpr ⟨c,mem_univ _,h c (mem_image.mpr
    ⟨u,mem_filter.mpr ⟨mem_univ _,.inr hc⟩,rfl⟩)⟩

end AH.Sweep.Panel.Collection
