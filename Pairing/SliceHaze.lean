module

public import Pairing.SliceVeil
public import Pairing.HazeQuota
public import Pairing.VeilRestrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projecting supply under one-plane score comparisons -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

open QXY QXY.Dipole Stack Plate Deck.Layout

variable {K : Type} [Fintype K] {n N b L : ℕ} {D B : ℝ} {p₀ : Bool → K × Site n}
  {d₀ : K × Site n → K × Site n → ℕ}

theorem local_winding (M : Mix (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p₀ η J)
    (R : Rates η D) (hz : 0 < M.mass) (hc : 2*(cap b k N:ℝ) ≤ D*R.H)
    (T : M.Criteria d₀ b k N planar)
    (hd : ∀ j x y, dist x y ≤ d₀ (j,x) (j,y))
    (hs : M.before R.H d₀ (tighten (tighten planar)))
    (v : Bool) (A : M.Axis L (fun e => Assigned.seam v e.2))
    (hn : 0 < L) (W : M.Field) (he : A.localError W B) :
    M.mass * ((Fintype.card K:ℝ) * (reward 8 / 64 - 2*B^2)) ≤
      M.realSum (fun j r f => (W j r f)^2) := by
  refine Veil.local_wind M R hz (T.cap_edges hc) ?_ v A hn W he
  intro μ hm j
  exact (T.applied planar_pos hm hz hs).restrict (f := fun x => (j,x))
    (fun _ _ hx => (Prod.mk.inj hx).2) (hd j) fun _ _ h => slice_iff.mp h

end AH.Fibre
