module

public import Pairing.LaneRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform label prices from unscaled ordinary and broken path masses -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

def base (c : ℝ) (D : ℕ) := c/(2*((D:ℝ)+3))
def share (c a : ℝ) (D : ℕ) := base c D / a

theorem share_pos (hc : 0 < c) (ha : 0 < a) (D : ℕ) : 0 < share c a D := by
  unfold share base
  positivity

def possible (u v : E → C) (p : Bool → C) (G : I → C → Prop)
    (i : I) (x : C) :=
  ∃ l b, eligible u v p G i l ∧ wants u v p b l = x

omit [Fintype I] [Fintype Y] [Fintype C] in
theorem terms (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hw : ∀ i y x, 0 ≤ W i y x)
    (hd : ∀ z x, (univ.filter fun e => endCell u v e z = x).card ≤ D)
    (hu : ∀ i y, (∑ x, W i ⟨y,none⟩ x) ≤ a/b)
    (hl : ∀ i y, possible u v p G i (d y) → c/b ≤ ∑ x, W i ⟨y,none⟩ x)
    (hs : ∀ i y z, G i (p z) → p (!z) = d y → c/b^2 ≤ ∑ x, W i ⟨y,some z⟩ x) :
    Terms u v p d (amount W b) G D (base c D / b) (share c a D) := by
  have hh : 0 < base c D := by unfold base; positivity
  refine ⟨amount_nn hb.le hw,(div_pos hh hb).le,(share_pos hc ha _).le,hd,?_,?_,?_⟩
  · intro i y
    simp only [amount,factor,ite_true,one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hu i y) (share_pos hc ha D).le) ?_
    unfold share
    exact le_of_eq (by field_simp)
  · intro i y l z he hi
    simp only [amount,factor,ite_true,one_mul]
    refine le_trans ?_ (hl i y ⟨l,z,he,hi⟩)
    rw [← mul_div_assoc,base,mul_div_cancel₀ _ (by positivity : (2:ℝ)*(D+3) ≠ 0)]
  intro i y z he hi
  simp only [amount,factor,reduceCtorEq,ite_false]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs i y z he hi) hb.le)
  rw [← mul_div_assoc,base]
  have heq : b * (c/b^2) = c/b := by field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hb.le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) D)]

end AH.Fibre.Lane
