module

public import Pairing.LaneShape
public import Pairing.LaneMix
public import Pairing.LaneLive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting geometric and unnormalized estimates to all label and interaction tests -/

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

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

open Deck.Layout Veil

structure Conditions (S : Sheet u v p b η J) (ρ : C → C → ℕ) (B k N : ℕ) (a : ℝ) : Prop where
  scale : 0 < b
  metric : Veil.Measure ρ
  growth : Growth ρ B
  shape : ∀ j, (S.L j).Local ρ k N
  hit : ∀ j, (S.L j).g.Safe (fun i y => Roll.draw ((S.L j).W i y))
    (tolerance B k N (tighten (tighten a)))
  nn : ∀ j e, 0 ≤ (S.L j).a e
  diag : ∀ j i, (S.L j).a (i,i) ≤ 1
  grad : ∀ j e, 2*(S.L j).a e ≤ Deck.Layout.budget (Veil.rate B N) (tighten a) ^
    (ρ ((S.L j).origin e.1) ((S.L j).origin e.2) + k + 1)

variable {S} {ρ : C → C → ℕ}

def Conditions.prove (h : S.Conditions ρ B k N a) : S.mix.Criteria ρ B k N a where
  growth := h.growth
  L j := (h.shape j).layout h.metric
  names j := (h.shape j).names
  ends j := (h.shape j).ends
  links j := (h.shape j).links h.metric h.scale
  hit := h.hit
  nn := h.nn
  diag := h.diag
  grad := h.grad

end Sheet
end AH.Fibre.Lane
