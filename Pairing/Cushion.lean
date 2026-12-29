module

public import Pairing.DeepEdge

/-! # A single integer weight protecting all the changes, even those with far apart ends -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
open Wick.Patch GibbsTrace Census.Group

variable {L k : ℕ} {χ : Node X I N → ℝ}
local notation "M₁" => spacetime δ t U μ β a T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U



structure Cushion (δ : I → X) (T : Record X N) {ι : Type} (r c : ι → Node X I N)
    (L k : ℕ) (χ : Node X I N → ℝ) (m : Node X I N → ℕ) : Prop where
  ceiling : ∀ z, m z ≤ k+1
  top : ∀ z, χ z = 0 → m z = k+1
  lip : ∀ u v, close δ T L u v → m u ≤ m v+1
  base : ∀ i z, (i ∉ Set.range r ∨ i ∉ Set.range c) → close δ T L i z → m z = 0

theorem deep.cushion {ι : Type} {r c : ι → Node X I N} (hp : deep δ T r c L k χ) :
    ∃ m, Cushion δ T r c L k χ m := by
  let S := univ.filter fun z => χ z = 0
  have hh (z : S) := hp z (mem_filter.mp z.property).2
  let f (z : S) := (hh z).choose
  have hf (z : S) : (∀ x y, neighbors δ x y → f z x ≤ f z y+1) ∧
      f z z.val.2 = 0 ∧ ∀ v, radius I T L (f z) z v ≤ k+1 →
        v ∈ Set.range r ∧ v ∈ Set.range c := (hh z).choose_spec
  let a (z : S) (v : Node X I N) := k+1 - radius I T L (f z) z v
  let m (v : Node X I N) := univ.sup fun z : S => a z v
  have lo (z : S) (v) : a z v ≤ m v := le_sup (f := fun z => a z v) (mem_univ z)
  have hi (v) : m v ≤ k+1 := Finset.sup_le fun z _ => Nat.sub_le _ _
  refine ⟨m,hi,fun z hz => le_antisymm (hi z) ?_,fun u v he => ?_,fun i z hi' he => ?_⟩
  · let z' : S := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    have hv : radius I T L (f z') z z = 0 := centered (hf z').2.1
    exact le_trans (le_of_eq (show k+1 = a z' z from (congrArg (k+1 - ·) hv).symm)) (lo z' z)
  · refine Finset.sup_le fun z _ => ?_
    have h₁ := he.flip.radius_le (hf z).1 z
    have h₂ := lo z v
    unfold a at h₂ ⊢
    omega
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ => ?_)
  have h₁ := he.radius_le (hf u).1 u
  have h₂ : k+1 < radius I T L (f u) u i := by
    by_contra! hn
    have hv := (hf u).2.2 i hn
    exact hi'.elim (fun h => h hv.1) (fun h => h hv.2)
  unfold a
  omega

end AH.Sweep.Panel
