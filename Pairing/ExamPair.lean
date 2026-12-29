module

public import Pairing.ExamRare
public import Pairing.ExamOpen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pair comparisons allowing exterior tests of arbitrary finite range -/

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

open QXY QXY.Dipole Plate Cubic Quotas
variable {n h : ℕ} {x y : Cell n} {w₂ : Site n} {H A₀ D₀ : ℝ}
omit [Fintype C] [Fintype E]

theorem pair_3 (A : Album (Cell n) J) (hz : 0 < A.mass)
    (hp : Prices (share c a D) 1 H A₀ q h)
    (T : A.Fits Link.src Link.dst (pins3 x y) (route gap (pins3 x y)) B k N D b a c
      (tune (penny 1 q ^ 2)))
    (hs : A.marks b c H (route gap (pins3 x y)) (tighten (tighten (tune (penny 1 q ^ 2))))) :
    A.mass ≤ 2178 * b * (A.opened true + A.opened false) := by
  have ht := T.sheet.pair_3 (hz.trans_eq T.mass.symm) hp T.conditions (T.marks hs)
  exact T.mass.symm.le.trans (ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add (T.open_le _) (T.open_le _)) (mul_nonneg (by norm_num) T.pos.le)))

theorem pair_2 (A : Album (Site n) J) (R : Rates (share c a D) D₀)
    (hz : 0 < A.mass) (hc : 2*(Deck.Layout.cap B k N:ℝ) ≤ D₀*R.H)
    (T : A.Fits Prod.fst tip (Park.pins w₂) (route dist (Park.pins w₂)) B k N D b a c
      (tune planar))
    (hs : A.marks b c R.H (route dist (Park.pins w₂)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w₂:ℝ)) ^ (-(384*softness) : ℝ) * (A.mass/4) ≤
      b * (A.opened true + A.opened false) := by
  have ht := T.sheet.pair_2 R (hz.trans_eq T.mass.symm) hc T.conditions (T.marks hs)
  rw [T.mass] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add (T.open_le _) (T.open_le _)) T.pos.le)

end Album
end AH.Fibre.Lane
