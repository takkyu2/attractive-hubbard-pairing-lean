module

public import Pairing.ReserveCount

/-! # Counting only the short trips visible in a reassigned closed recording -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane.Frame
open Function Label Roll QXY.Ray

variable {C X : Type} (L : Frame C) {a b : ℝ} {r : L.Perm} {o : C}

theorem reserve_from (start : L.I → X) (V : Finset X)
    (hf : ∀ x ∈ V, ∃ i, start i = x ∧ L.good a b i ∧ L.G i o ∧ L.d (r i) = o) :
    (V.card : ℝ) ≤ L.reserve a b r o := by
  unfold reserve supply
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_image_le (f := start))
  intro x hx
  obtain ⟨i,hi,ha,hg,hd⟩ := hf x hx
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩
  rw [Label.near,hd]
  exact ⟨rfl,⟨ha,hg⟩,rfl⟩

end AH.Fibre.Lane.Frame
