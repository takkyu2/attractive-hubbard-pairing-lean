module

public import Pairing.FibreSnap

/-! # The first radius determining a finite test from the values inside a ball -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function Fibre

variable {I A Ω R : Type} {z w v : Ω} {r : R} {i : I}

structure Exam (I A Ω R : Type) where
  view : Ω → I → A
  inj : Injective view
  allowed : Ω → Prop
  force : I → Prop
  rank : R → I → ℕ
  test : R → Ω → Prop

namespace Exam
variable (H : Exam I A Ω R)

def success (z : Ω) := ∀ r, H.test r z

def suspect (z : Ω) (r : R) (i : I) :=
  ∃ v, H.allowed v ∧ ¬ H.test r v ∧
    ∀ j, H.rank r j < H.rank r i → H.view z j = H.view v j

def reads (z : Ω) (i : I) := H.force i ∨ ∃ r, H.suspect z r i

def follows (z w : Ω) := ∀ i, H.reads z i → H.view z i = H.view w i

def key (z : Ω) := snap (H.reads z) (H.view z)

variable {H}

theorem nearer (h : H.suspect z r i) {j : I} (hj : H.rank r j ≤ H.rank r i) :
    H.suspect z r j := by
  obtain ⟨v,hv,he,hh⟩ := h
  exact ⟨v,hv,he,fun k hk => hh _ (hk.trans_le hj)⟩

theorem forced (h : H.suspect z r i) (hf : H.follows z w) : H.suspect w r i := by
  obtain ⟨v,hv,he,hh⟩ := id h
  exact ⟨v,hv,he,fun j hj => (hf j (.inr ⟨r,nearer h hj.le⟩)).symm.trans (hh j hj)⟩

variable [Fintype I]

theorem first (hv : H.allowed v) (he : ¬ H.test r v) (hz : z ≠ v) :
    ∃ i, H.suspect z r i ∧ H.view z i ≠ H.view v i ∧
      ∀ j, H.view z j ≠ H.view v j → H.rank r i ≤ H.rank r j := by
  let S := univ.filter fun i => H.view z i ≠ H.view v i
  have hs : S.Nonempty := by
    by_contra hn
    exact hz (H.inj (funext fun j => Classical.byContradiction fun h =>
      hn ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  obtain ⟨i,hi,hm⟩ := exists_min_image S (H.rank r) hs
  have hh (j) (hj : H.view z j ≠ H.view v j) :=
    hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  exact ⟨i,⟨v,hv,he,fun j hj => Classical.byContradiction fun h =>
    hj.not_ge (hh j h)⟩,(mem_filter.mp hi).2,hh⟩

end Exam
end AH.Roll
