module

public import Pairing.VeilPick
public import Pairing.VeilPlane
public import Pairing.FibreRoom
public import Pairing.PlateTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opening a pair in a planar interacting trajectory sum -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Label Plate QXY QXY.Dipole Fibre

def planar := ((2:ℝ)^starting)⁻¹

theorem planar_pos : 0 < planar := by unfold planar; positivity

theorem plane : Measure (@dist n) := ⟨by simp,dist_symm,dist_tri⟩

variable {J : Type} [Fintype J] {η D : ℝ} {a₀ : Site n}

theorem two (M : Mix Prod.fst tip (Park.pins a₀) η J) (T : Rates η D)
    (hz : 0 < M.mass) (hc : M.sparse (D*T.H))
    (hs : ∀ μ, M.plan.Samples μ id M.mass →
      Rare μ dist (fun o => M.plan.need T.H (M.plan.before o)) planar) :
    reward 192 * (1+(QXY.R a₀:ℝ)) ^ (-(384*softness) : ℝ) * (M.mass/4) ≤
      M.cutSum true + M.cutSum false := by
  obtain ⟨μ,hm⟩ := M.choose hz
  rw [← M.opened,← M.opened]
  exact hm.two hz (M.capacity hc) (hs μ hm).thin

end AH.Veil
