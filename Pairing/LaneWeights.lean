module

public import Pairing.LaneRate
public import Pairing.HazeTie
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exterior specified by path weights, compatible restrictions and local interactions -/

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

structure Data (u v : E → C) (p : Bool → C) (b η : ℝ) where
  I : Type
  Y : Type
  X : Type
  R : Type
  names : Fintype I
  ends : Fintype Y
  tracks : Fintype X
  pairs : Fintype R
  present : Nonempty X
  d : Y → C
  G : I → C → Prop
  W : I → Pick Y → X → ℝ
  nn : ∀ i y x, 0 ≤ W i y x
  D : ℕ
  α : ℝ
  terms : Terms u v p d (amount W b) G D α η
  g : Graph I (Pick Y) X R
  origin : I → C
  dist : C → C → ℕ
  a : I × I → ℝ
  V : (I → Pick Y) → (I → X) → Finset I → ℝ
  localV : Graph.localTo V
  costs : ∀ r w, singly w → raw (amount W b) w r ≠ 0 → ∀ f, g.factor (line r w) f ≠ 0 →
    BoundedOn a (V (line r w) f) (active W (line r w) f)

attribute [instance] Data.names Data.ends Data.tracks Data.pairs Data.present

namespace Data
variable (L : Data u v p b η)

def deck : Deck u v p η where
  I := L.I
  Y := L.Y
  X := L.X
  R := L.R
  names := L.names
  ends := L.ends
  tracks := L.tracks
  pairs := L.pairs
  d := L.d
  K := amount L.W b
  G := L.G
  D := L.D
  α := L.α
  terms := L.terms
  P i a := Roll.draw (L.W i a)
  dice := normalized L.nn
  g := L.g
  o := Ranking.rank
  dist i := Ranking.level (fun j => L.dist (L.origin i) (L.origin j))
  ord := Ranking.inject
  near _ := Ranking.unique _
  a := L.a
  V := Roll.supported L.W L.V
  reads := supported_local L.localV
  bound r w hw hr := on_face (L.costs r w hw hr)

end Data
end AH.Fibre.Lane
