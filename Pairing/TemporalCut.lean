module

public import Pairing.CutMass

/-! # At most two temporal cut rows per selected site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open Patch GibbsTrace

variable {X ι τ : Type} {n : ℕ} {R : Pins n X}
  [Fintype ι] [Fintype τ] {r : ι → Grid n X} {c : τ → Grid n X}

theorem cut_temporal (D : Finset X) (l h : ℕ)
    (hr : Function.Injective r) (hc : Function.Injective c) (hn : ∀ i, (c i).1 ≠ 0) :
    Patch.volume ((wall (backbone R) (backbone R) (mask D l h)).submatrix r c) ≤
      2 * (D.card:ℝ) := by
  let A := (wall (backbone R) (backbone R) (mask D l h)).submatrix r c
  have he (x : ι × τ) (hx : x ∈ edges A) := cut_link D l h (hn x.2)
    (R := R) (u := r x.1) (mem_filter.mp hx).2
  let f := fun x : ι × τ => ((r x.1).1.val,(r x.1).2)
  have hs : (edges A).image f ⊆ ({l,h} : Finset ℕ) ×ˢ D := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,hd,ht,_⟩ := he x hx
    exact mem_product.mpr ⟨by simpa using ht,hd⟩
  have hi : Set.InjOn f (edges A) := by
    intro x hx y hy hh
    obtain ⟨h₁,h₂,_,_,_⟩ := he x hx
    obtain ⟨h₃,h₄,_,_,_⟩ := he y hy
    obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    have hr' : r x.1 = r y.1 := Prod.ext (Fin.ext ha) hb
    rw [hr'] at h₁ h₂
    exact Prod.ext (hr hr') (hc (Prod.ext (Fin.ext (h₂.symm.trans h₄)) (h₁.symm.trans h₃)))
  have ht : (edges A).card ≤ 2 * D.card := by
    rw [← card_image_of_injOn hi]
    have hm : ({l,h} : Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    exact (card_le_card hs).trans (by rw [card_product]; exact Nat.mul_le_mul_right _ hm)
  have hu (x y) : |A x y| ≤ 1 := by
    by_cases hf : A x y = 0
    · simp [hf]
    exact (he (x,y) (mem_filter.mpr ⟨mem_univ _,hf⟩)).2.2.2.2
  exact (volume_bound A zero_le_one hu ht).trans_eq (by simp)

theorem positive_stamp {z : Placed n X} (L : SqR (Grid n X))
    (i : (z.tile L).Port) : (z.target L i).1 ≠ 0 := by
  have hu (s : Span n X) (i : s.Idx) : (s.pos i).1 ≠ 0 :=
    ne_of_gt ((Fin.zero_le _).trans_lt (s.loc i).1)
  cases z with
  | quiet s p => exact hu _ _
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i with
    | inl i => exact hu s i
    | inr i => exact hu d i

end AH.Wick.Clock
