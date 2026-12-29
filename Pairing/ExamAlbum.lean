module

public import Pairing.ExamEq
public import Pairing.LanePair
public import Pairing.LaneWind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrate over exterior data before disclosing any tentative paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

structure Album (C J : Type) where
  L : J → Frame C
  P : ∀ j, (L j).Tests
  price : J → ℝ
  nn : ∀ j, 0 ≤ price j

namespace Album
variable [Fintype J] (A : Album C J)

abbrev Field := ∀ j, (A.L j).Perm → (A.L j).Paths → ℝ
abbrev Key (b c : ℝ) := Σ j, (A.P j).Key b c

def cost (j : J) (r : (A.L j).Perm) (f : (A.L j).Paths) :=
  A.price j * (A.P j).paid r (shut _) f

def sum (F : A.Field) := ∑ j, ∑ r, ∑ f, A.cost j r f * F j r f

def mass := A.sum (fun _ _ _ => 1)

def opened (z : Bool) := ∑ j, A.price j *
    ∑ i, ∑ r, ∑ f, (A.P j).paid r (cut i z) f

structure Fits (A : Album C J) (u v : E → C) (p : Bool → C) (ρ : C → C → ℕ)
    (B k N D : ℕ) (b a c ξ : ℝ) where
  pos : 0 < b
  metric : Veil.Measure ρ
  growth : Growth ρ B
  ready : ∀ j, (A.L j).Ready u v p ρ B k N D b a c (tolerance B k N (tighten (tighten ξ)))
  h : ∀ j, (A.L j).I × (A.L j).I → ℝ
  approx : ∀ j, (A.L j).Changes (h j)
  nn : ∀ j e, 0 ≤ h j e
  diag : ∀ j i, h j (i,i) ≤ 1
  grad : ∀ j e, 2*h j e ≤ Deck.Layout.budget (Veil.rate B N) (tighten ξ) ^
    (ρ ((A.L j).origin e.1) ((A.L j).origin e.2) + k + 1)

namespace Fits
variable {A} (T : A.Fits u v p ρ B k N D b a c ξ)
def sheet : Sheet u v p b (share c a D) (A.Key b c) where
  L k := (A.P k.1).data (T.ready k.1) (T.approx k.1) k.2
  price k := A.price k.1
  nn k := A.nn k.1

omit [Fintype J] in
theorem conditions : T.sheet.Conditions ρ B k N ξ where
  scale := T.pos
  metric := T.metric
  growth := T.growth
  shape j := (T.ready _).shape ((A.P _).efforts j.2) (T.approx _)
  hit j := (T.ready _).protected ((A.P _).efforts j.2)
  nn j := T.nn j.1
  diag j := T.diag j.1
  grad j := T.grad j.1
end Fits

end Album
end AH.Fibre.Lane
