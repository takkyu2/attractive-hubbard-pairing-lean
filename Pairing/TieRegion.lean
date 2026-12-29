module

public import Pairing.TieRecord

/-! # Membership tests for corrected and frozen coordinates independent of decidable equality -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

variable {u v c : E → ℤ} {x y' : E → Off}

omit [Fintype E] [Fintype I] in
theorem region_iff : e ∈ K.region J ↔ ∃ i ∈ J, e ∈ K.used i := mem_biUnion

omit [Fintype E] [Fintype I] in
theorem frozen_iff : e ∈ K.frozen J T ↔ e ∈ T ∧ e ∉ K.region J := mem_sdiff

variable {G K}
omit [Fintype I] in
theorem keep.used_iff (h : K.keep G F u v T J) {i : I} (hi : i ∈ J) :
    e ∈ K.used i ↔ e ∈ K.ready i ∧ e ∉ F := by
  rw [← h.2.1,frozen_iff]
  constructor
  · intro he
    exact ⟨K.inside i he,fun hm => hm.2 ((K.region_iff).mpr ⟨i,hi,he⟩)⟩
  rintro ⟨hs,hn⟩
  have hu : e ∈ K.region J :=
    Classical.byContradiction fun h' => hn ⟨h.1.1.2 i hi hs,h'⟩
  obtain ⟨j,hj,he⟩ := K.region_iff.mp hu
  by_cases hh : i = j
  · subst j; exact he
  exact False.elim (disjoint_left.mp (K.separate _ _ (h.1.1.1 i hi j hj hh)) hs he)

omit [Fintype I] in
theorem keep.total_iff (h : K.keep G F u v T J) : e ∈ T ↔ e ∈ F ∨ e ∈ K.region J := by
  rw [← h.2.1,frozen_iff]
  have he : e ∈ K.region J → e ∈ T := fun he => K.all_in h.1.1 he
  tauto

omit [Fintype I] in
theorem keep.core (h : K.keep G F u v T J) (he : e ∉ T) :
    |u e| ≤ (G.h:ℤ) :=
  Tie.core_iff.mp (h.1.2.2.2 e (mem_compl.mpr he)).2

omit [Fintype I] in
theorem permit_of {x : E → Off}
    (ha : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → K.apart i j)
    (hu : ∀ i ∈ J, ∀ e, e ∈ K.used i ↔ e ∈ K.ready i ∧ e ∉ F)
    (ht : ∀ e, e ∈ T ↔ e ∈ F ∨ e ∈ K.region J)
    (hp : ∀ i ∈ J, K.takes i x)
    (hz : ∀ e ∈ F, x e = 0) (hc : ∀ e ∉ T, (x e).1 = (x e).2 ∧ (x e).2 ∈ core G.h) :
    K.permit G J T x ∧ K.frozen J T = F := by
  have he : K.frozen J T = F := by
    ext e
    rw [K.frozen_iff,ht]
    have hh : e ∈ K.region J → e ∉ F := by
      intro h
      obtain ⟨i,hi,hs⟩ := K.region_iff.mp h
      exact ((hu i hi e).mp hs).2
    tauto
  refine ⟨⟨⟨ha,?_⟩,hp,he.symm ▸ hz,fun e hm => hc e (mem_compl.mp hm)⟩,he⟩
  intro i hi e he'
  by_cases hf : e ∈ F
  · exact (ht e).mpr (.inl hf)
  exact (ht e).mpr (.inr (K.region_iff.mpr ⟨i,hi,(hu i hi e).mpr ⟨he',hf⟩⟩))

end Kit
end AH.Tie
