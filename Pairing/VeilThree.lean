module

public import Pairing.VeilCube
public import Pairing.FibreSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cubic opening comparison for interacting trajectories with exponential shortage costs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Cubic Label Fibre Quotas

variable {J : Type} [Fintype J] {η Z H B₀ : ℝ} {x y : Cell n}
  {L : Plan Link.src Link.dst (pins3 x y) η J} {v : Ω → L.Out}

theorem cubic_sum [Fintype Ω] (h : L.Samples μ v Z) (hz : 0 < Z)
    (hp : Prices η 1 H B₀ q k)
    (hs : Rare μ gap (fun o => L.need H (L.before (v o))) (penny 1 q ^ 2)) :
    Z ≤ 2178 * (L.openSum true + L.openSum false) := by
  obtain ⟨l,V,hc,hg⟩ := hs.cubic
  exact h.three hz hp (types l) hc hg

attribute [local instance] Mix.outcomes

theorem three (M : Mix Link.src Link.dst (pins3 x y) η J)
    (hz : 0 < M.mass) (hp : Prices η 1 H B₀ q k)
    (hs : ∀ μ, M.plan.Samples μ id M.mass →
      Rare μ gap (fun o => M.plan.need H (M.plan.before o)) (penny 1 q ^ 2)) :
    M.mass ≤ 2178 * (M.cutSum true + M.cutSum false) := by
  obtain ⟨μ,hm⟩ := M.choose hz
  rw [← M.opened,← M.opened]
  exact cubic_sum hm hz hp (hs μ hm)

end AH.Veil
