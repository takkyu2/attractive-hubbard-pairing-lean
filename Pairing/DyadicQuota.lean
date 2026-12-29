module

public import Pairing.HazeQuota
public import Pairing.DyadicTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling mixed defects with a smaller distance on the initial mark test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Mix.Criteria
open Deck.Layout
variable {M : Mix u v p η J} {x : Ω → M.plan.Out} {b N : ℕ}

theorem reduced {d' : C → C → ℕ} (T : M.Criteria d b k N a) (hi : ∀ a b, d' a b ≤ d a b)
    (ha : 0 < a) (h : M.plan.Samples μ x M.mass) (hz : 0 < M.mass)
    (hb : M.before H d' (tighten (tighten a))) :
    Rare μ d' (fun o => M.plan.need H (M.view x o)) a := by
  have hp : 0 < tighten (tighten a) := by unfold tighten; positivity
  have hu := (M.contacts h hz hp.le fun j =>
    (T.L j).contacts T.growth (T.names j) (T.ends j) (T.links j) hp (T.hit j)
      (T.diag j)).reduce hi
  have hv := (M.flags h hz fun j =>
    (T.L j).reads T.growth (T.names j) (sq_nonneg _) (T.nn j) (T.grad j)).reduce hi
  exact (((M.previous h hz hb).union hu (sq_nonneg _)).union hv ha.le).down
    fun _ => M.shortage H _

end Mix.Criteria
end AH.Fibre
