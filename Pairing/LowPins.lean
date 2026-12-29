module

public import Pairing.LowUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Retaining both opening colors where the original endpoint supplies are sufficient -/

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

variable {m k : ℕ} {H R : Finset E} {t : E → ℤ}

namespace Contract
variable (h : Contract u v p d K P G η)
include h

theorem pinless (w : I → Option Bool) (r : I ≃ Y) (z : Bool)
    (hs : B ≤ supply G d w r (p z)) :
    trials u v p d P w r (fun a _ => bit (¬∃ i, a i = pin z)) ≤
      Low.price η B 0 * raw K w r := by
  have he := h.missing w r ({z} : Finset Bool) (X := fun x => (pin x,false)) (Z := p)
    (B := B) (T := 0) (fun i j he => by simpa [pin] using he)
    (fun x => ⟨.inr (.inl x),false,rfl,rfl⟩) (fun a _ => ¬∃ i, a i = pin z)
  rw [card_singleton,pow_one] at he
  apply he
  intro a b _ ha j hj
  obtain rfl := mem_singleton.mp hj
  refine ⟨hs,(sum_eq_zero fun i _ => bit_false (fun he =>
    ha ⟨i,(Prod.mk.inj he).1⟩)).le⟩

theorem unpinned (w : I → Option Bool) (r : I ≃ Y) (hs : ∀ z, B ≤ supply G d w r (p z)) :
    trials u v p d P w r (fun a _ => bit (¬hasPins a)) ≤
      2 * Low.price η B 0 * raw K w r := by
  have he := h.combine w r univ (fun a _ => ¬hasPins a) (fun z a _ => ¬∃ i, a i = pin z)
    (by
      intro a _ ha
      obtain ⟨z,hz⟩ := not_forall.mp ha
      exact ⟨z,mem_univ _,hz⟩) _ (fun z _ => h.pinless w r z (hs z))
  rwa [card_univ,Fintype.card_bool,Nat.cast_ofNat,← mul_assoc] at he

end Contract
end AH.Label
