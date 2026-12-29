module

public import Pairing.Stencil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Close the row and mixed-cost hypotheses before the first test is read -/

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
local notation "B₀" => Stencil.album Z

variable [Fintype E] [Fintype C]

def fits {h : ℝ} (hp : 0 < b) (hr : Measure ρ) (hg : Growth ρ B)
    (ht : ∀ j, (Z.L j).Ready u v p ρ B k N D b η c (tolerance B k N (tighten (tighten ξ))))
    (ha : ∀ j, (Z.A j).Distinct)
    (hx : ∀ j, Prices (Z.L j) (Z.A j) (Z.M j) ρ a h y ε)
    (hd : k ≤ a)
    (hm : Socket.Margin (Deck.Layout.budget (Veil.rate B N) (tighten ξ)) h y ε a k) :
    (B₀).Fits u v p ρ B k N D b η c ξ where
  pos := hp
  metric := hr
  growth := hg
  ready j := (ht j).measured (Z.M j) (Z.A j)
  h j := Socket.allowance ρ (Z.L j).origin (Deck.Layout.budget (Veil.rate B N) (tighten ξ)) k
  approx j := (hx j).apply (Z.M j) (ht j) (ha j) hd hm
  nn j e := by
    have ht' := hm.pos
    change 0 ≤ Socket.allowance _ _ _ _ _
    unfold Socket.allowance
    positivity
  diag j i := by
    unfold Socket.allowance
    refine le_trans (div_le_div_of_nonneg_right
      (pow_le_one₀ hm.pos.le hm.small) (by norm_num : (0:ℝ) ≤ 2)) (by norm_num)
  grad j e := by
    change 2 * Socket.allowance ρ (Z.L j).origin _ _ _ ≤ _
    unfold Socket.allowance
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_rfl

end Stencil
end AH.Fibre.Lane
