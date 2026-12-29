module

public import Pairing.HazeWidth
public import Pairing.HazeDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the contact tolerance after the local capacity is fixed -/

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

def allowance (b k N : ℕ) (a : ℝ) :=
  min (1/2) (a^(2*k+1) / (((cap b k N:ℝ) + 1) * (2*Real.exp 2)))

def tolerance (b k N : ℕ) (a : ℝ) := allowance b k N a / ((slots b k N:ℝ) + 1)

theorem allowance_pos (b k N : ℕ) (ha : 0 < a) : 0 < allowance b k N a := by
  unfold allowance
  exact lt_min (by norm_num) (by positivity)

theorem tolerance_pos (b k N : ℕ) (ha : 0 < a) : 0 < tolerance b k N a :=
  div_pos (allowance_pos _ _ _ ha) (by positivity)

theorem enough {m b k N : ℕ} (hm : m ≤ slots b k N) (ha : 0 < a) :
    (m:ℝ)*tolerance b k N a ≤ allowance b k N a := by
  refine le_trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
    (tolerance_pos _ _ _ ha).le) ?_
  rw [tolerance,mul_div_cancel₀ _ (by positivity : (slots b k N : ℝ)+1 ≠ 0)]

theorem enough_cost {m b k N : ℕ} (hm : m ≤ cap b k N) (ha : 0 < a) :
    (m:ℝ) * (2 * Real.exp (2*1) * allowance b k N a) ≤ a^(2*k+1) := by
  rw [mul_one,← mul_assoc]
  have h₀ := allowance_pos b k N ha
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity : (0:ℝ) ≤ 2*Real.exp 2)) h₀.le) ?_
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)

def contacts (hg : Growth d b) (hn : L.limited N) (ho : owned M N) (hl : L.Links)
    (ha : 0 < a) (hs : M.g.Safe M.P (tolerance b k N a)) (hc : ∀ i, M.a (i,i) ≤ 1) :
    M.Contact d (2*k) a :=
  ⟨_,_,1,hs,(allowance_pos b k N ha).le,min_le_left ..,
    fun i => enough (L.width hg hn ho hl i) ha,hc,
    fun x => enough_cost (L.groups hg hn x) ha,L.close_contacts hl⟩

end Layout
end Deck
end AH.Fibre
