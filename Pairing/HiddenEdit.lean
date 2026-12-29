module

public import Pairing.PanelScreen
public import Pairing.Elevated

/-! # Further edits wholly behind the mask do not change the wall -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Wick.Patch GibbsTrace

variable {τ : Type} [LinearOrder τ] [Fintype σ] [Fintype τ] {T' : Record X N}
  {A' : τ → Placed (Depth N (width X I)) X} {a : I}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "M₁" => spacetime δ t U μ β a T
local notation "M₂" => spacetime δ t U μ β a T'
local notation "r₁" => origin Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₁" => position Λ A
local notation "c₂" => position Λ₂ A'

open Census.Group
local notation "Y" => dilate t U

variable {L k : ℕ}


variable {χ : Node X I N → ℝ} {Z : SqR (Node X I N)}

omit [LinearOrder σ] [LinearOrder τ] [Fintype σ] [Fintype τ] in
theorem covered_edit (h : Cover M₁ M₂ r₁ c₁ r₂ c₂ χ)
    (hp : deep δ T r₁ c₁ L k χ) (he : masked χ M₂ Z) :
    Cover M₁ Z r₁ c₁ r₂ c₂ χ := by
  refine ⟨h.ri,h.ci,h.ri',h.ci',h.rs,h.cs,?_,?_,h.incoming,h.outgoing⟩
  · intro u hu v
    rw [h.rows _ hu]
    exact of_not_not fun hn => hu (hp.inside _ (he u v (Ne.symm hn)).1).1
  intro v hv u
  rw [h.cols _ hv]
  exact of_not_not fun hn => hv (hp.inside _ (he u v (Ne.symm hn)).2).2

omit [LinearOrder σ] [LinearOrder τ] [Fintype σ] [Fintype τ] in
theorem hidden_wall (he : masked χ M₂ Z) : wall M₁ Z χ = wall M₁ M₂ χ := by
  ext u v
  simp only [wall,Matrix.of_apply]
  by_cases hv : Z u v = M₂ u v
  · rw [hv]
  rw [(he _ _ hv).1,zero_mul,zero_mul]

omit [LinearOrder σ] [LinearOrder τ] [Fintype σ] [Fintype τ] in
theorem masked_backbone {H : SqR (Node X I N)} (he : masked χ Λ H) (i : I) :
    masked χ (spacetime δ t U μ β i T) (backbone ℛ + H) := by
  intro u v hn
  exact he u v (fun hv => hn (by rw [split_spacetime,Matrix.add_apply,Matrix.add_apply,hv]))

end AH.Sweep.Panel
