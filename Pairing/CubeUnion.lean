module

public import Pairing.CubeGrantLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A union of two sparse sets without any independence assumption -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

variable {Y : Ω → Finset (Cell n)} {d : ℝ}

theorem union_bits (D P Q : Finset (Cell n)) :
    bit (D ⊆ P ∪ Q) ≤ ∑ S ∈ D.powerset, bit (S ⊆ P ∧ D \ S ⊆ Q) := by
  by_cases h : D ⊆ P ∪ Q
  · have hh : D \ (D ∩ P) ⊆ Q := fun x hx =>
      (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left fun hp =>
        (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
    rw [bit_true h]
    refine le_trans (bit_true (And.intro (inter_subset_right (s₁ := D) (s₂ := P)) hh)).ge ?_
    exact single_le_sum (f := fun S => bit (S ⊆ P ∧ D \ S ⊆ Q))
      (fun _ _ => bit_nn _) (mem_powerset.mpr inter_subset_left)
  rw [bit_false h]
  exact sum_nonneg fun _ _ => bit_nn _

theorem both_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h₁ : a ≤ b^2)
    (h₂ : a ≤ c^2) : a ≤ b*c := by
  rcases le_total b c with h|h
  · exact h₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h hb)
  exact h₂.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h hc)

theorem Sparse.union (h : Sparse μ X (c^2) (q^2)) (h' : Sparse μ Y (d^2) (q^2))
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 ≤ q) :
    Sparse μ (fun o => X o ∪ Y o) (c*d) (2*q) := by
  intro D
  apply (μ.mono fun o => union_bits D (X o) (Y o)).trans
  rw [μ.total (fun S o => bit (S ⊆ X o ∧ D \ S ⊆ Y o))]
  have he := sum_le_sum (s := D.powerset) (f := fun S => μ (fun o => bit
    (S ⊆ X o ∧ D \ S ⊆ Y o))) (g := fun _ => (c*d)*q^D.card) (by
    intro S hs
    have h₁ := (μ.mono (fun o => bit_mono
      (And.left : S ⊆ X o ∧ D \ S ⊆ Y o → S ⊆ X o))).trans (h S)
    have h₂ := (μ.mono (fun o => bit_mono
      (And.right : S ⊆ X o ∧ D \ S ⊆ Y o → D \ S ⊆ Y o))).trans (h' (D \ S))
    rw [← pow_mul,mul_comm 2,pow_mul,← mul_pow] at h₁ h₂
    refine (both_le (by positivity) (by positivity) h₁ h₂).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,Nat.add_comm,card_sdiff_add_card_eq_card (mem_powerset.mp hs)]
    )
  refine he.trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,mul_pow]
  push_cast
  ring

end AH.Cubic
