module

public import Pairing.StencilJoin
public import Pairing.StencilRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the physical determinants over accepted placements -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock Veil Deck.Layout

variable {C J E σ : Type} [Fintype σ] [DecidableEq σ]
    {u v : E → C} {p : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ}

namespace Stencil

variable (Z : Stencil C J σ) (j : J)
local notation "L₀" => Stencil.L Z j
local notation "A₀" => Stencil.A Z j
local notation "M₀" => Stencil.M Z j
local notation "B₀" => Stencil.album Z

variable [Fintype J]
def closedFee (r : (L₀).Perm) (f : (L₀).Paths) :=
  if Z.passes j r (shut _) f then Z.scale j * (M₀ (line r (shut _)) f univ).det^2 else 0

def openFee (z : Bool) (i : (L₀).I) (r : (L₀).Perm) (f : (L₀).Paths) :=
  if Z.passes j r (cut i z) f then Z.scale j *
    (force (M₀ (line r (cut i z)) f univ) (fun _ : Fin 1 => (A₀).gain z)
      (fun _ => (A₀).loss z)).det^2 else 0

variable {Z} (ha : ∀ j, (Z.A j).Distinct) (hm : ∀ j, Socket.determined (Z.M j))
    (hs : ∀ j, Z.prepared j)
include ha hm hs

theorem sum_closed (F : ∀ j, (Z.L j).Perm → (Z.L j).Paths → ℝ) :
    (B₀).sum F = ∑ j, ∑ r, ∑ f, Z.closedFee j r f * F j r f := by
  refine sum_congr rfl fun j _ => ?_
  change (∑ r : (Z.L j).Perm, ∑ f : (Z.L j).Paths, (B₀).cost j r f * F j r f) = _
  exact sum_congr rfl fun r _ => sum_congr rfl fun f _ =>
    congrArg (· * F j r f) (cost (ha j) (hm j) (hs j) r f)

theorem sum_open (z : Bool) :
    (B₀).opened z = ∑ j, ∑ i, ∑ r, ∑ f, Z.openFee j z i r f := by
  unfold Album.opened
  refine sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_congr rfl fun f _ =>
    opened (ha j) (hm j) (hs j) i z r f

end Stencil
end AH.Fibre.Lane
