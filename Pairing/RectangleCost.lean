module

public import Pairing.TemporalCut
public import Pairing.PulseMass
public import Pairing.Comparisons
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A mask with just two time cuts and the full spatial link budget -/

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


variable {D : Finset X} {l h : ℕ}
local notation "χ" => mask (n := Depth N (width X I)) D l h

theorem wall_eq (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) (u v : Node X I N) :
    wall M₁ M₂ χ u v = (χ u - χ v) * M₁ u v := by
  rw [wall,Matrix.of_apply]
  by_cases he : M₁ u v = M₂ u v
  · rw [he]; ring
  rw [hd u v he]; ring

theorem split_cost (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) (u v : Node X I N) :
    |wall M₁ M₂ χ u v| ≤ |wall (backbone ℛ) (backbone ℛ) χ u v| + |Λ u v| := by
  rw [wall_eq hd,split_spacetime,Matrix.add_apply,mul_add,wall,Matrix.of_apply,
    mul_comm _ (χ v),← sub_mul]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mask_le _ _ _ _ _)

omit [LinearOrder σ] [LinearOrder τ] in
theorem wall_cost (ha : Tiled ℛ Λ A) (ha' : Tiled ℛ₂ Λ₂ A')
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hd : ∀ u v, M₁ u v ≠ M₂ u v → χ u = 0) :
    Wick.Patch.volume ((wall M₁ M₂ χ).submatrix r₁ c₂) ≤
      2 * D.card + charge I t β (spread I T A univ) := by
  have hh := cut_temporal (R := ℛ) D l h ha.row_inj ha'.column_inj
    (fun i => positive_stamp (z := A' i.1) Λ₂ i.2)
  refine le_trans ?_ (add_le_add hh (line_volume ha ha'.column_inj ht hβ hμ))
  unfold Wick.Patch.volume
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => split_cost hd _ _

end AH.Sweep.Panel
