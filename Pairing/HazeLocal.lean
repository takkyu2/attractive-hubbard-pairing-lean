module

public import Pairing.HazeFee
public import Pairing.VeilRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds from a local cap on the number of selected names -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

namespace Layout
variable {M} (L : M.Layout d k) {N b : ℕ}

def cap (b k N : ℕ) := b*(2*k+1)^4*N
def limited (N : ℕ) := ∀ c, (univ.filter fun i => L.origin i = c).card ≤ N

theorem names (hg : Growth d b) (hn : L.limited N) (x : C) :
    (L.namesAt x k).card ≤ cap b k N := people hg L.origin hn x k

theorem groups (hg : Growth d b) (hn : L.limited N) (x : C) :
    (M.group x).card ≤ cap b k N := by
  refine le_trans (card_le_card ?_) (L.names hg hn x)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,L.reach _ _ (M.mem_group.mp hi)⟩

theorem population (hg : Growth d b) (hn : L.limited N) (x : C) (r : ℕ) :
    ((L.namesAt x (2*r)).card:ℝ) ≤ (Veil.rate b N:ℝ)^(r+1) := by
  exact_mod_cast (people hg L.origin hn x (2*r)).trans (bounds b N r)

def reads (hg : Growth d b) (hn : L.limited N) (ha : 0 ≤ a)
    (h₀ : ∀ e, 0 ≤ M.a e)
    (hf : ∀ e, 2*M.a e ≤ budget (Veil.rate b N) a ^ (L.span e + 1)) : M.FlagsAt d a :=
  L.flags ha (by unfold Veil.rate; positivity) (L.population hg hn) h₀ hf

theorem rooms (hg : Growth d b) (hn : L.limited N) (x y : C) :
    (univ.filter fun i => M.G i x ∨ M.G i y).card ≤ 2 * cap b k N := by
  have hs : (univ.filter fun i => M.G i x ∨ M.G i y) ⊆ M.group x ∪ M.group y :=
    fun i hi => mem_union.mpr ((mem_filter.mp hi).2.imp (M.mem_group.mpr) (M.mem_group.mpr))
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (L.groups hg hn x) (L.groups hg hn y)))

end Layout
end Deck
end AH.Fibre
