module

public import Pairing.ListDebt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining two dependent families of obstruction certificates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

open Cubic
variable {I L : Type} {S : Ω → Finset I} {T : Ω → Finset L}
  {g : I → ℝ} {f : L → ℝ}

omit [Fintype J] [Fintype E] in
theorem combine (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i)
    (h : Grants μ S 1 (fun i => (g i)^2)) (k : Grants μ T 1 (fun i => (f i)^2)) :
    Grants μ (fun o => (S o).disjSum (T o)) 1 (Sum.elim g f) := by
  intro R
  let A := R.toLeft
  let B := R.toRight
  have hh (o) (ho : R ⊆ (S o).disjSum (T o)) : A ⊆ S o ∧ B ⊆ T o :=
    ⟨fun _ hx => inl_mem_disjSum.mp (ho (mem_toLeft.mp hx)),
     fun _ hx => inr_mem_disjSum.mp (ho (mem_toRight.mp hx))⟩
  have he : (∏ x ∈ R, Sum.elim g f x) = (∏ i ∈ A, g i) * (∏ i ∈ B, f i) := by
    have he := prod_disjSum R.toLeft R.toRight (Sum.elim g f)
    rw [toLeft_disjSum_toRight] at he
    exact he
  rw [one_mul,he]
  rcases le_total (∏ i ∈ A, g i) (∏ i ∈ B, f i) with h'|h'
  · have hx := h A
    rw [one_mul,prod_pow,sq] at hx
    exact (μ.mono fun o => bit_mono fun ho => (hh o ho).1).trans
      (hx.trans (mul_le_mul_of_nonneg_left h' (prod_nonneg fun _ _ => hg _)))
  have hx := k B
  rw [one_mul,prod_pow,sq] at hx
  exact (μ.mono fun o => bit_mono fun ho => (hh o ho).2).trans
    (hx.trans (mul_le_mul_of_nonneg_right h' (prod_nonneg fun _ _ => hf _)))

omit [Fintype J] [Fintype E] in
theorem combine_labels {n k m : ℕ} {x : I → Cell n} {y : L → Cell n}
    {r : I → ℕ} {s : L → ℕ} (h : Labels x r k) (h' : Labels y s m) :
    Labels (Sum.elim x y) (Sum.elim r s) (k+m) := by
  refine ⟨by rintro (i|j); exact h.pos _; exact h'.pos _,?_⟩
  intro R l hh
  have ha := h.bound R.toLeft l (fun i hi => hh (.inl i) (mem_toLeft.mp hi))
  have hb := h'.bound R.toRight l (fun j hj => hh (.inr j) (mem_toRight.mp hj))
  have he : R.card = R.toLeft.card + R.toRight.card := by
    rw [← card_disjSum,toLeft_disjSum_toRight]
  rw [he,add_mul]
  refine Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
    (hb.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨.inl i,mem_toLeft.mp hi,rfl⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨.inr j,mem_toRight.mp hj,rfl⟩

end AH.Quotas
