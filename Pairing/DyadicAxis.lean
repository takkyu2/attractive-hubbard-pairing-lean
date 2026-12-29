module

public import Pairing.SliceVeil
public import Pairing.DyadicPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Winding variance from one logarithmic witness family on each slice -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Label Plate QXY QXY.Dipole Fibre Stack

variable {J K : Type} [Fintype J] [Fintype K] {η D B₀ : ℝ} {N : ℕ}
  {p₀ : Bool → K × Site n}

attribute [local instance] Mix.outcomes

theorem dyadic_wind (M : Mix (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p₀ η J)
    (T : Rates η D) (hz : 0 < M.mass) (hc : M.sparse (D*T.H))
    (hs : ∀ μ, M.plan.Samples μ id M.mass → ∀ k,
      Rare μ (Dyadic.metric dist) (fun o => sliceAt k (M.plan.need T.H (M.plan.before o))) planar)
    (d : Bool) (A : M.Axis N (fun e => Assigned.seam d e.2))
    (hn : 0 < N) (W : M.Field) (he : A.localError W B₀) :
    M.mass * ((Fintype.card K:ℝ) * (reward 8 / 64 - 2*B₀^2)) ≤
      M.realSum (fun j r f => (W j r f)^2) := by
  obtain ⟨μ,hm⟩ := M.choose hz
  rw [← M.restore hm]
  have hl : M.plan.Layers μ id T.H := fun k => Dyadic.planar (hs μ hm k)
  exact mul_le_mul_of_nonneg_left
    (hm.localized hz (M.capacity hc) hl d A.axis hn A.step
      (fun _ h => A.short (M.support hm hz h)) (M.read W)
      (fun _ _ _ h h' hk => A.local_diff he (M.support hm hz h) (M.support hm hz h') hk)) hz.le

end AH.Veil
