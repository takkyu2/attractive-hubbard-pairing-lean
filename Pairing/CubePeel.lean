module

public import Pairing.CubeFade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A disjoint first-component recursion with a reserved subset -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

def premium (g : ℝ) (U D B C : Finset (Cell n)) :=
  bit (D ⊆ U) * g^(shared U D B C).card

theorem premium_nn (hg : 1 ≤ g) (U D B C : Finset (Cell n)) :
    0 ≤ premium g U D B C :=
  mul_nonneg (bit_nn _) (pow_nonneg (zero_le_one.trans hg) _)

theorem premium_step (hg : 1 ≤ g) (U D B C : Finset (Cell n)) (x : Cell n) :
    premium g U D (insert x B) C ≤
      premium g U D B C + ∑ P ∈ animals x D C, g^P.card * premium g U (D ∪ P) B C := by
  have h₀ := zero_le_one.trans hg
  have hn (P : Finset (Cell n)) (_ : P ∈ animals x D C) :
      0 ≤ g^P.card * premium g U (D ∪ P) B C :=
    mul_nonneg (pow_nonneg h₀ _) (premium_nn hg ..)
  by_cases hx : x ∈ shared U D (insert x B) C
  · obtain ⟨P,hp,hd,_,hc,he⟩ := touched.mp hx
    have hm := animal.mpr ⟨hp.chain,he,hd,hc⟩
    apply le_trans _ (le_add_of_nonneg_of_le (premium_nn hg ..) (single_le_sum hn hm))
    rw [premium,premium,union_subset_iff,and_iff_left hp.inside,mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg
      ((card_le_card (remove hp he)).trans (card_union_le ..))) (bit_nn _)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hg (card_le_card (skip hx))) (bit_nn _)) (sum_nonneg hn)

def Sparse (μ : Mean Ω) (X : Ω → Finset (Cell n)) (c q : ℝ) :=
  ∀ D, μ (fun o => bit (D ⊆ X o)) ≤ c*q^D.card

def fee (ε : ℝ) (B C : Finset (Cell n)) :=
  ∏ x ∈ B, (1+2*ε*nearby x C)

theorem fee_nn (he : 0 ≤ ε) (B C : Finset (Cell n)) : 0 ≤ fee ε B C :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg (by positivity) (nearby_nn ..))

theorem charge_node (hc : 0 ≤ c) (hq : 0 ≤ q) (hg : 1 ≤ g)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : choices*(g*q) ≤ ε/4)
    (D B C : Finset (Cell n)) (x : Cell n) :
    ∑ P ∈ animals x D C, g^P.card * (c*q^(D ∪ P).card * fee ε B C) ≤
      (2*ε*nearby x C)*(c*q^D.card * fee ε B C) := by
  have ht := fee_nn he B C
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (fade_sum (mul_nonneg (zero_le_one.trans hg) hq) hs he he' x D C) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun P hp => le_of_eq ?_
  rw [card_union_of_disjoint (animal.mp hp).2.2.1,pow_add,mul_pow]
  ring

end AH.Cubic
