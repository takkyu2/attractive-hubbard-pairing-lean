module

public import Pairing.PolyPositive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weights of the exact decomposition and the cost of inserting one prescribed type -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

variable [Fintype X] (hs : P.Small w)
include hs

theorem weight_nn (U S : Finset I) (T : Finset X) :
    0 ≤ P.layer S (P.residual U) T := by
  rw [layer]
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => P.nn _) ((P.positive hs U).1 _).1.le
  exact le_rfl

theorem cost (U : Finset I) (D T : Finset X) :
    P.residual U (T \ D) ≤ 2^D.card * P.residual U T := by
  have hh := ((P.positive hs U).1 T).2 (T \ D) sdiff_subset
  have he := (P.positive hs U).1
  rw [abs_of_pos (he _).1] at hh
  have hc : T.card ≤ D.card + (T \ D).card :=
    by
      have hv := card_le_card (show T ⊆ D ∪ (T \ D) from by
        intro x hx; by_cases h : x ∈ D
        · exact mem_union_left _ h
        exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩))
      exact hv.trans (card_union_le ..)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(T \ D).card)
  apply hh.trans
  rw [mul_comm _ (P.residual U T),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) (he _).1.le

def price (i : I) := P.amount i * 2^(P.used i).card
theorem prescribed (U : Finset I) (hi : i ∉ S) (T : Finset X) :
    P.layer (insert i S) (P.residual U) T ≤ P.price i * P.layer S (P.residual U) T := by
  have hu := P.nn i
  have hp : 0 ≤ P.price i := by unfold price; positivity
  rw [layer]
  split
  · rename_i h
    have hm := (P.mix_more hi).mp h.1
    have ht : P.present S T := fun j hj => h.2 j (mem_insert_of_mem hj)
    have hd : T \ (insert i S).biUnion P.used = (T \ S.biUnion P.used) \ P.used i := by
      ext x; simp only [biUnion_insert,mem_sdiff,mem_union]; tauto
    rw [layer,ite_eq_left ⟨hm.1,ht⟩,hd,prod_insert hi,price]
    apply le_trans (mul_le_mul_of_nonneg_left (P.cost hs U (P.used i) (T \ S.biUnion P.used))
      (mul_nonneg hu (prod_nonneg fun _ _ => P.nn _)))
    exact le_of_eq (by ring)
  exact mul_nonneg hp (P.weight_nn hs ..)

end System
end AH.Cluster
