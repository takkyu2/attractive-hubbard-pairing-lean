module

public import Pairing.RideBound

/-! # Both endpoints are attained on a confined component -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def ridePart (A : σ → Placed n X) (u w : Fin (n+1)) (i : σ) [Fintype σ] :=
  univ.filter fun j => sameRide A i j ∧ during A u w j

variable [Fintype σ]
  (g : Tiled R L A) (hp : Progress A) (hf : filled L A u w Z)
  (hi : (A i).live = true) (h : enclosed A u w Z i) (hd : during A u w i)

include hd in
theorem ridePart_nonempty : (ridePart A u w i).Nonempty :=
  ⟨i,mem_filter.mpr ⟨mem_univ _,.inl .refl,hd⟩⟩

include g hp hf hi h hd

theorem enclosed.early :
    ∃ j, sameRide A i j ∧ across A j u ∧ Ride A j i := by
  obtain ⟨j,hj,hj'⟩ := exists_min_image (ridePart A u w i) (fun z => (A z).enters.1)
    (ridePart_nonempty hd)
  obtain ⟨_,hs,h₁,h₂⟩ := mem_filter.mp hj
  have hu : (A j).enters.1 ≤ u := by
    by_contra! hn
    obtain ⟨k,hk,he⟩ := enclosed.prev g hp hf hi h hs hn h₁
    have heq : (A k).leaves.1 = (A j).enters.1 := congrArg Prod.fst hk
    have hlt := (hp k).trans_eq heq
    exact hlt.not_ge (hj' k (mem_filter.mpr
      ⟨mem_univ _,he,hlt.le.trans h₁,hn.trans_eq heq.symm⟩))
  refine ⟨j,hs,⟨hu,h₂⟩,?_⟩
  rcases hs with hs|hs
  · rcases Ride.order hs hp with rfl|he
    · exact .refl
    exact (hd.2.not_ge (he.trans hu)).elim
  exact hs

theorem enclosed.late (hw : R w = none) :
    ∃ j, sameRide A i j ∧ across A j w ∧ Ride A i j := by
  obtain ⟨j,hj,hj'⟩ := exists_max_image (ridePart A u w i) (fun z => (A z).leaves.1)
    (ridePart_nonempty hd)
  obtain ⟨_,hs,h₁,h₂⟩ := mem_filter.mp hj
  have hu : w < (A j).leaves.1 := by
    by_contra! hn
    have hn' : (A j).leaves.1 < w := lt_of_le_of_ne hn fun he => by
      have hh := (Placed.live_pins (g.valid j)).2
      rw [he,hw] at hh
      contradiction
    obtain ⟨k,hk,he⟩ := enclosed.next g hp hf hi h hs h₂ hn'
    have heq : (A j).leaves.1 = (A k).enters.1 := congrArg Prod.fst hk
    have hlt := heq.trans_lt (hp k)
    exact hlt.not_ge (hj' k (mem_filter.mpr
      ⟨mem_univ _,he,heq.ge.trans hn,h₂.trans hlt⟩))
  refine ⟨j,hs,⟨h₁,hu⟩,?_⟩
  rcases hs with hs|hs
  · exact hs
  rcases Ride.order hs hp with rfl|he
  · exact .refl
  exact (hu.not_ge (he.trans hd.1)).elim

end AH.Wick.Clock
