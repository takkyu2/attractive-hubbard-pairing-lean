module

public import Pairing.ExamAxis
public import Pairing.ExamRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second moment lower bound with exterior tests and frozen neighbours -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Album
variable [Fintype J] (A : Album C J)

open QXY QXY.Dipole Plate Stack
variable {K : Type} [Fintype K] {n L : ℕ} {D₀ B₀ : ℝ} {p₀ : Bool → K × Site n}
  {d₀ : K × Site n → K × Site n → ℕ}

theorem variance (A : Album (K × Site n) J)
    (R : Rates (share c a D) D₀) (hz : 0 < A.mass)
    (hc : 2*(Deck.Layout.cap B k N:ℝ) ≤ D₀*R.H)
    (T : A.Fits (Stack.lift K (@Prod.fst (Site n) Bool)) (Stack.lift K tip) p₀
      d₀ B k N D b a c planar)
    (hd : ∀ j x y, dist x y ≤ d₀ (j,x) (j,y))
    (hs : A.marks b c R.H d₀ (tighten (tighten planar)))
    (v : Bool) (S : A.Lifts (Stack.lift K (@Prod.fst (Site n) Bool))
      (Stack.lift K tip) L (fun e => Assigned.seam v e.2))
    (hn : 0 < L) (W : A.Field) (he : S.error W B₀) :
    A.mass * ((Fintype.card K:ℝ) * (reward 8 / 64) - B₀^2) ≤
      A.sum (fun j r f => (W j r f)^2) := by
  have h := T.sheet.variance R (hz.trans_eq T.mass.symm) hc T.conditions hd
    (T.marks hs) v (S.axis T) hn (T.lift W) (S.exact T he)
  rw [T.mass] at h
  exact h.trans_eq (T.sum (fun j r f => (W j r f)^2))

end Album
end AH.Fibre.Lane
