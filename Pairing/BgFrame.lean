module

public import Pairing.BgSite
public import Pairing.BgProd
public import Pairing.BgStay
public import Pairing.BgLoss
public import Pairing.LaneProof
public import Pairing.LaneFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Data before fixing names to resolve exterior tests and small row sums -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

structure Frame (C : Type) where
  I : Type
  Y : Type
  X : Type
  R : Type
  names : Fintype I
  ends : Fintype Y
  tracks : Fintype X
  pairs : Fintype R
  present : Nonempty X
  origin : I → C
  d : Y → C
  G : I → C → Prop
  permit : I → Pick Y → Prop
  W : I → Pick Y → X → ℝ
  nn : ∀ i y x, 0 ≤ W i y x
  g : Graph I (Pick Y) X R
  V : (I → Pick Y) → (I → X) → Finset I → ℝ

attribute [instance] Frame.names Frame.ends Frame.tracks Frame.pairs Frame.present

abbrev Frame.Lock (L : Frame C) := Background L.I (Pick L.Y) L.X

namespace Frame
variable (L : Frame C) (T : L.Lock) {i : L.I} {y : Pick L.Y} {x : L.X}

abbrev Perm := L.I ≃ L.Y
abbrev Paths := L.I → L.X

def good (b c : ℝ) (i : L.I) :=
  ∀ y, L.permit i y → 2*c/units b y.s ≤ ∑ x, L.W i y x

def picked (T : L.Lock) (i : L.I) (z : C) := i ∉ T.fixed ∧ L.G i z

def risk (b c q : ℝ) (y : Pick L.Y) := q*c/units b y.s

structure Ready (L : Frame C) (u v : E → C) (p : Bool → C) (ρ : C → C → ℕ)
    (B k N D : ℕ) (b a c q : ℝ) : Prop where
  pos : 0 < b
  top : 0 < a
  floor : 0 < c
  tiny : 0 ≤ q
  afford : (2 * cap B k N:ℕ) * q ≤ 1
  metric : Veil.Measure ρ
  growth : Growth ρ B
  reach : ∀ i x, L.G i x → ρ (L.origin i) x ≤ k
  names : ∀ x, (univ.filter fun i => L.origin i = x).card ≤ N
  ends : ∀ x, (univ.filter fun y => L.d y = x).card ≤ N
  once : Injective fun e => (L.g.left e,L.g.right e)
  close : ∀ e, ρ (L.origin (L.g.left e)) (L.origin (L.g.right e)) ≤ k
  short : ∀ i y x, L.W i y x ≠ 0 → ρ (L.d y.y) (L.origin i) ≤ k
  degree : ∀ z x, (univ.filter fun e => endCell u v e z = x).card ≤ D
  capSum : ∀ i y, (∑ x, L.W i ⟨y,none⟩ x) ≤ a/b
  ordinary : ∀ i y, possible u v p L.G i (L.d y) → L.permit i ⟨y,none⟩
  source : ∀ i y z, L.G i (p z) → p (!z) = L.d y → L.permit i ⟨y,some z⟩
  menu : ∀ e y y', (y,y') ∈ L.g.menu e → L.permit (L.g.left e) y ∧ L.permit (L.g.right e) y'
  sparse : Background.Sparse L.g L.W (L.risk b c q)

structure Changes (L : Frame C) (h : L.I × L.I → ℝ) : Prop where
  localV : Graph.localTo L.V
  costs : ∀ (r : L.Perm) w, singly w →
    (∀ i, ∃ x, L.W i (line r w i) x ≠ 0) → ∀ (f : L.Paths) S,
    Background.inside L.g L.W (line r w) f S → BoundedOn h (L.V (line r w) f) S

end Frame
end AH.Fibre.Lane
