module

public import Pairing.SliceHaze
public import Pairing.LaneAxis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-plane error under trajectory conditioning -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

open Veil QXY QXY.Dipole Plate Stack
namespace Sheet
variable [Fintype J] {K : Type} [Fintype K] {n L : ℕ} {D₀ B₀ : ℝ} {p₀ : Bool → K × Site n}
  {d₀ : K × Site n → K × Site n → ℕ}

def Lifts.localError {S : Sheet (Stack.lift K (@Prod.fst (Site n) Bool))
    (Stack.lift K tip) p₀ b η J} {s : K × Bond n → ℤ}
    (A : S.Lifts L s) (W : S.Field) (D₀ : ℝ) :=
  ∀ h j r f r' f', S.cost j r f ≠ 0 → S.cost j r' f' ≠ 0 →
    unchanged (S.L j).d h r r' f f' →
    |W j r f - W j r' f' - (A.turns j r f - A.turns j r' f')| ≤ D₀

theorem local_variance (S : Sheet (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p₀ b η J)
    (R : Rates η D₀) (hz : 0 < S.closedMass)
    (hc : 2*(Deck.Layout.cap B k N:ℝ) ≤ D₀*R.H)
    (T : S.Conditions d₀ B k N planar)
    (hd : ∀ j x y, dist x y ≤ d₀ (j,x) (j,y))
    (hs : S.marks R.H d₀ (tighten (tighten planar)))
    (v : Bool) (A : S.Lifts L (fun e => Assigned.seam v e.2))
    (hn : 0 < L) (W : S.Field) (he : A.localError W B₀) :
    S.closedMass * ((Fintype.card K:ℝ) * (reward 8 / 64 - 2*B₀^2)) ≤
      S.sum (fun j r f => (W j r f)^2) := by
  have hm := Fibre.local_winding S.mix R (hz.trans_eq S.mass.symm) hc T.prove hd
    (S.initial hs) v A.axis hn W (fun h j r f r' f' hh hh' =>
      he h j r f r' f' ((S.live j r f).mp hh) ((S.live j r' f').mp hh'))
  rw [← S.mass,← S.sums]
  exact hm

end Sheet
end AH.Fibre.Lane
