module

public import Pairing.HazeMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform price for all candidate entries incident at a given name -/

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

theorem degree (hg : Growth d b) (hn : L.limited N) (hl : L.Links) (i : M.I) :
    (univ.filter (M.g.incident i)).card ≤ 2 * cap b k N := by
  let U := L.namesAt (L.origin i) k
  let T := ({i} : Finset M.I)
  refine (card_le_card_of_injOn (fun e => (M.g.left e,M.g.right e))
    (t := (T ×ˢ U) ∪ (U ×ˢ T)) ?_ hl.once.injOn).trans ?_
  · intro e he
    have hd := hl.close e
    rcases (mem_filter.mp he).2 with h|h
    · rw [L.metric.symm,h] at hd
      exact mem_union.mpr (.inl (mem_product.mpr ⟨mem_singleton.mpr h,
        mem_filter.mpr ⟨mem_univ _,hd⟩⟩))
    rw [h] at hd
    exact mem_union.mpr (.inr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,
      mem_singleton.mpr h⟩))
  refine (card_union_le ..).trans ?_
  simp only [T,card_product,card_singleton,mul_one,one_mul,two_mul]
  exact Nat.add_le_add (L.names hg hn _) (L.names hg hn _)

def slots (b k N : ℕ) := (2*cap b k N) * (cap b k N*3)^2

theorem width (hg : Growth d b) (hn : L.limited N) (ho : owned M N) (hl : L.Links)
    (i : M.I) : M.g.width i ≤ slots b k N := by
  have hm (e) : (M.g.menu e).card ≤ (cap b k N * 3)^2 := by
    refine (card_le_card (hl.choices e)).trans ?_
    rw [card_product,sq]
    exact Nat.mul_le_mul (L.choices hg ho hl _) (L.choices hg ho hl _)
  refine (sum_le_sum (fun e _ => hm e)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (L.degree hg hn hl i)

end Layout
end Deck
end AH.Fibre
