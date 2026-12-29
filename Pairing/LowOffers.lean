module

public import Pairing.LowDraw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One common shortage estimate for the three uses of the row experiment -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

variable {J : Type} {S : Finset J} {B T : ℝ}

variable {X : J → Ticket Y E C} {Z : J → C}

theorem Contract.missing (h : Contract u v p d K P G η)
    (w : I → Option Bool) (r : I ≃ Y) (S : Finset J)
    (hi : Injective X) (ht : ∀ j, addresses u v p (X j) (Z j))
    (A : (I → Tag Y E C) → (I → Bool) → Prop)
    (ha : ∀ a b, mass u v p d P w r a b ≠ 0 → A a b →
      ∀ j ∈ S, B ≤ supply G d w r (Z j) ∧ copiesOf a b (X j) ≤ T) :
    (∑ a, ∑ b, mass u v p d P w r a b * bit (A a b)) ≤
      Low.price η B T ^ S.card * raw K w r := by
  let F := draw u v p d P w r
  have hk (i) : ∑ x, F i x ≤ K i (r i) (w i) := by
    rw [Fintype.sum_prod_type]; exact h.bound ..
  have hn (i x) : 0 ≤ F i x := stake_nn u v p d P h.pos ..
  have hh (i) (x) (_ : x ∈ S.image X) :
      atRow u v p G d w r i x → η * K i (r i) (w i) ≤ F i x := h.chance w r i x
  change (∑ a : I → Tag Y E C, ∑ b : I → Bool, (∏ i, F i (a i,b i)) * bit (A a b)) ≤ _
  rw [paired,← card_image_of_injective S hi]
  apply Low.bill hn hk hh h.prob
  intro f hf hA x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have he := ha (fun i => (f i).1) (fun i => (f i).2) hf hA j hj
  refine ⟨he.1.trans_eq ?_,he.2⟩
  obtain ⟨l,b,hl,hd⟩ := ht j
  rw [hl,← hd]
  rfl

end AH.Label
