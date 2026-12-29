module

public import Pairing.HazeOffer
public import Pairing.HazePrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Volume-independent tolerances for moving from the original ensemble to label supply -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Mix
variable (M : Mix u v p η J) {x : Ω → M.plan.Out}

open Deck.Layout
variable {b N : ℕ}

structure Criteria (M : Mix u v p η J) (d : C → C → ℕ) (b k N : ℕ) (a : ℝ) where
  growth : Growth d b
  L : ∀ j, (M.part j).Layout d k
  names : ∀ j, (L j).limited N
  ends : ∀ j, owned (M.part j) N
  links : ∀ j, (L j).Links
  hit : ∀ j, (M.part j).g.Safe (M.part j).P (tolerance b k N (tighten (tighten a)))
  nn : ∀ j e, 0 ≤ (M.part j).a e
  diag : ∀ j i, (M.part j).a (i,i) ≤ 1
  grad : ∀ j e, 2*(M.part j).a e ≤
    budget (Veil.rate b N) (tighten a) ^ ((L j).span e + 1)

namespace Criteria
variable {M} (T : M.Criteria d b k N a)

omit [Fintype J] in
theorem cap_edges (h : M.Criteria d b k N a) {B : ℝ}
    (hb : 2*(cap b k N:ℝ) ≤ B) : M.sparse B := by
  intro j e
  refine le_trans ?_ hb
  exact_mod_cast (h.L j).rooms h.growth (h.names j) (u e) (v e)

include T in
theorem applied (ha : 0 < a) (h : M.plan.Samples μ x M.mass) (hz : 0 < M.mass)
    (hb : M.before H d (tighten (tighten a))) :
    Rare μ d (fun o => M.plan.need H (M.view x o)) a := by
  have hp : 0 < tighten (tighten a) := by unfold tighten; positivity
  exact M.supply h hz ha.le hb
    (fun j => (T.L j).contacts T.growth (T.names j) (T.ends j) (T.links j) hp (T.hit j)
      (T.diag j))
    (fun j => (T.L j).reads T.growth (T.names j) (sq_nonneg _) (T.nn j) (T.grad j))

end Criteria
end Mix
end AH.Fibre
