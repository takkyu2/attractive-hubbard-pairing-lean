module

public import Pairing.BgFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control all incident fees using the volume-independent clash allowance -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Frame
variable (L : Frame C) (T : L.Lock) {i : L.I} {y : Pick L.Y} {x : L.X}

variable {L T} (H : L.Ready u v p ρ B k N D b a c q)
    (hT : ∀ i, i ∉ T.fixed → L.good b c i)

theorem affordable (B k N : ℕ) (hξ : 0 < ξ) :
    (2 * cap B k N : ℕ) * tolerance B k N ξ ≤ 1 := by
  have hn : 2 * cap B k N ≤ slots B k N := by
    by_cases h : cap B k N = 0
    · simp [h]
    exact Nat.le_mul_of_pos_right _ (by have := Nat.pos_of_ne_zero h; positivity)
  exact (enough hn hξ).trans ((min_le_left _ _).trans (by norm_num))

include H
theorem Ready.fees (i : L.I) : (Background.edges L.g i).card ≤ 2 * cap B k N := by
  let U := univ.filter fun j => ρ (L.origin j) (L.origin i) ≤ k
  let J := ({i} : Finset L.I)
  refine (card_le_card_of_injOn (fun e => (L.g.left e,L.g.right e))
    (t := (J ×ˢ U) ∪ (U ×ˢ J)) ?_ H.once.injOn).trans ?_
  · intro e he
    have hd := H.close e
    rcases (mem_filter.mp he).2 with h|h
    · rw [H.metric.symm,h] at hd
      exact mem_union.mpr (.inl (mem_product.mpr ⟨mem_singleton.mpr h,
        mem_filter.mpr ⟨mem_univ _,hd⟩⟩))
    rw [h] at hd
    exact mem_union.mpr (.inr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,
      mem_singleton.mpr h⟩))
  have hm : U.card ≤ cap B k N := people H.growth L.origin H.names _ _
  refine (card_union_le ..).trans ?_
  simp only [J,card_product,card_singleton,mul_one,one_mul,two_mul]
  exact Nat.add_le_add hm hm

theorem Ready.available (i : L.I) : ((Background.edges L.g i).card:ℝ)*q ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.fees i)) H.tiny).trans H.afford

end Frame
end AH.Fibre.Lane
