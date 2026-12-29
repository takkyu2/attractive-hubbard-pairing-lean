module

public import Pairing.SocketRead
public import Pairing.ExamAlbum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembling the physical determinant sectors into a family of tested exteriors -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock Veil Deck.Layout


variable {C J E σ : Type} [Fintype σ] [DecidableEq σ]
    {u v : E → C} {p : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ}

structure Stencil (C J σ : Type) [Fintype σ] [DecidableEq σ] where
  L : J → Frame C
  A : ∀ j, Socket (L j).I (L j).Y σ
  M : ∀ j, ((L j).I → Pick (L j).Y) → (L j).Paths → Finset (L j).I → SqR σ
  P : ∀ j, ((L j).measured (A j) (M j)).Tests
  initial : ∀ j, (L j).Perm
  paths : ∀ j, (L j).Paths
  scale : J → ℝ
  nn : ∀ j, 0 ≤ scale j

namespace Stencil

variable (Z : Stencil C J σ) (j : J)
local notation "L₀" => Stencil.L Z j
local notation "A₀" => Stencil.A Z j
local notation "M₀" => Stencil.M Z j
local notation "P₀" => Stencil.P Z j
local notation "L₁" => Frame.measured L₀ A₀ M₀

def base :=
  (A₀).mass (line (Z.initial j) (shut _)) ∅ (M₀ (line (Z.initial j) (shut _)) (Z.paths j) ∅)

def album : Album C J where
  L j := (Z.L j).measured (Z.A j) (Z.M j)
  P := Z.P
  price j := Z.scale j * Z.base j
  nn j := by
    apply mul_nonneg (Z.nn _)
    unfold base Socket.mass Socket.fill
    split
    · exact sq_nonneg _
    exact le_rfl

local notation "B₀" => Stencil.album Z

def passes (r : (L₀).Perm) (w : (L₀).I → Option Bool) (f : (L₀).Paths) :=
  (P₀).accepted (r,w,f) ∧ Background.inside (L₀).g (L₀).W (line r w) f univ

def prepared :=
  ∀ (r : (L₀).Perm) w, singly w → ∀ f, Z.passes j r w f →
    ((A₀).links (line r w) ∅).valid (M₀ (line r w) f ∅) ∧
      ((A₀).links (line r w) univ).valid (M₀ (line r w) f univ)

end Stencil
end AH.Fibre.Lane
