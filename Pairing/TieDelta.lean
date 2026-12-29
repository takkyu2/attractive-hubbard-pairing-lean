module

public import Pairing.TieInput
import Mathlib.Tactic.Abel

/-! # Writing the total displacement as a disjoint sum of the local repairs -/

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

def delta (A : Finset E) (x : E → Off) (e : E) :=
  if e ∈ A then (x e).1 - (x e).2 else 0

variable {G K}

omit [Fintype I] in
theorem keep.same (h : K.keep G F u v T J) (he : e ∉ K.region J) : v e = u e := by
  by_cases hh : e ∈ T
  · have he' := h.fixed (h.2.1 ▸ (show e ∈ K.frozen J T from mem_sdiff.mpr ⟨hh,he⟩))
    exact he'.1.trans he'.2.symm
  exact (h.1.2.2.2 e (mem_compl.mpr hh)).1

omit [Fintype I] in
theorem keep.diff (h : K.keep G F u v T J) :
    v-u = ∑ i ∈ J, delta (K.used i) (offsets v u) := by
  ext e
  rw [Finset.sum_apply]
  by_cases he : e ∈ K.region J
  · obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
    rw [sum_eq_single_of_mem i hi,delta,ite_eq_left hi']
    · rfl
    intro j hj hji
    exact ite_eq_right (disjoint_left.mp (K.clear h.1.1 i hi j hj (Ne.symm hji)) hi')
  rw [Pi.sub_apply,h.same he,sub_self]
  exact (sum_eq_zero fun i hi => ite_eq_right fun hei => he (mem_biUnion.mpr ⟨i,hi,hei⟩)).symm

omit [Fintype I] in
theorem keep.add {A : Type} [AddCommGroup A] (M : (E → ℤ) →+ A)
    (hm : ∀ i x, K.takes i x → M (delta (K.used i) x) = 0)
    (h : K.keep G F u v T J) (c : E → ℤ) : M (c+u) = M (c+v) := by
  have he : M v - M u = 0 := by
    rw [← map_sub,h.diff,map_sum]
    exact sum_eq_zero fun i hi => hm i _ (h.1.2.1 i hi)
  rw [map_add,map_add,sub_eq_zero.mp he]

end Kit
end AH.Tie
