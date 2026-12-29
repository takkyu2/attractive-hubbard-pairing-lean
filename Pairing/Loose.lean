module

public import Pairing.WeightedPort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Allow a weak inverse entry to compensate for an arbitrarily long source -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {σ α : Type} [Fintype σ] [LinearOrder σ] [Fintype α] [LinearOrder α]
  {P : σ → Piece} {x y : α → Ports P} {w : α → ℝ} {S : Finset α} {r p : ℝ}

structure Loose (P : σ → Piece) (x y : α → Ports P) (g f : Ports P → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ g i
  source : ∀ i, 0 ≤ f i
  unit : 1 ≤ a
  tile : ∀ i j, i.1 = j.1 → g i ≤ a * f j ∨ |(basic P)⁻¹ i j| * g i ≤ a * f j
  step : ∀ k, f (y k) ≤ a * g (x k)

namespace Ordered

variable (h : Ordered P x y w S r p) {g f : Ports P → ℝ} {a : ℝ}
    (hg : Loose P x y g f a)

include h hg

theorem loose_initial (i j : Ports P) :
    |(basic P)⁻¹ i j| * g i ≤ a * r^2 * f j * height P r i := by
  have hr := h.large
  have ha := hg.unit
  have hv : 1 ≤ height P r i := by unfold height; split <;> simp [hr]
  have hg' := hg.source j
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hv)
  by_cases e : i.1 = j.1
  · have hk : |(basic P)⁻¹ i j| ≤ r^2 := by
      obtain ⟨s,u⟩ := i
      obtain ⟨s',v⟩ := j
      change s = s' at e
      subst s'
      rw [basic,joint_inverse _ (fun s => Piece.nz (h.pieces s)),blockDiagonal'_apply_eq]
      exact Piece.all_bound hr (h.pieces _) _ _
    rcases hg.tile i j e with ht|ht
    · exact (mul_le_mul hk ht (hg.nonneg _) (sq_nonneg _)).trans_eq (by ring)
    apply ht.trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hr)) hg'
  rw [cross_zero _ h.pieces _ _ e,abs_zero,zero_mul]
  positivity

theorem loose_entry (i : Ports P) (k : α) (he : i.1 = (y k).1) :
    |(basic P)⁻¹ i (y k)| * g i * |w k| * height P r (x k) ≤
      r * height P r i * price P x y w r k * (a^2 * g (x k)) := by
  have hr := h.large
  have ha := hg.unit
  have hv (z : Ports P) : 1 ≤ height P r z ∧ height P r z ≤ r := by
    unfold height; split <;> simp [hr]
  have h₁ : a * f (y k) ≤ a^2 * g (x k) := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.step k) (by positivity)
  rcases hg.tile i (y k) he with ht|ht
  · calc
      _ = |(basic P)⁻¹ i (y k)| * |w k| * height P r (x k) * g i := by ring
      _ ≤ _ := mul_le_mul (h.weighted_entry i k) (ht.trans h₁) (hg.nonneg _)
        (by
          have hz := (hv i).1
          exact mul_nonneg (by positivity) ((abs_nonneg _).trans (mass_ge _ _ _ _ hr _)))
  have h₂ : |w k| * height P r (x k) ≤ r * height P r i * price P x y w r k := by
    apply (mul_le_mul_of_nonneg_left (hv _).2 (abs_nonneg _)).trans
    rw [mul_comm]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (hv i).1)
      (mass_ge _ _ _ _ hr _) (abs_nonneg _) (mul_nonneg (by positivity) (zero_le_one.trans (hv _).1))
  rw [mul_assoc _ |w k|,mul_comm _ (|w k| * _)]
  exact mul_le_mul h₂ (ht.trans h₁) (mul_nonneg (abs_nonneg _) (hg.nonneg _))
    ((mul_nonneg (abs_nonneg _) (zero_le_one.trans (hv _).1)).trans h₂)

end Ordered
end AH.Wick.Clock
