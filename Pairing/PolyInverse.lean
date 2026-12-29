module

public import Pairing.PolyBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A relative inverse bound without a series over words of incompatible insertions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

variable [Fintype X]

theorem extend (hs : P.Small w) (h : P.bound w U) (hi : i ∉ U) (hv : V ⊆ U)
    (he : P.apply (insert i U) f = P.apply V g) (hm : box T g M) :
    box T (f-g) ((Real.exp (∑ j ∈ insert i U \ V, w j) - 1)*M) := by
  let y := P.solve U (P.apply V g)
  have hy : P.apply U y = P.apply V g := P.eqn ..
  have h₁ := P.single hs h hi (he.trans hy.symm) (P.bound_full h hv hy hm)
  have h₂ := h V hv _ _ hy T M hm
  have hb := h₁.plus h₂
  rw [sub_add_sub_cancel] at hb
  apply hb.mono
  have hh : insert i U \ V = insert i (U \ V) := by
    ext j
    rw [mem_sdiff,mem_insert,mem_insert,mem_sdiff]
    have hx : i ∉ V := fun h => hi (hv h)
    by_cases hj : j = i
    · simp [hj,hx]
    simp [hj]
  rw [hh,sum_insert (fun h => hi (mem_sdiff.mp h).1),Real.exp_add]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w i))
    (mul_nonneg (Real.exp_pos (∑ j ∈ U \ V, w j)).le hm.pos)
  linarith only [hh]

theorem inverse (hs : P.Small w) (U : Finset I) : P.bound w U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro V hv f g he T M hm
    by_cases hh : U ⊆ V
    · have h := Subset.antisymm hv hh
      subst V
      rw [P.injective _ he]
      intro R hR
      simp
    obtain ⟨i,hi,hv'⟩ := not_subset.mp hh
    have hs' : V ⊆ U.erase i :=
      fun j hj => mem_erase.mpr ⟨fun h => hv' (h ▸ hj),hv hj⟩
    have h := P.extend hs (ih _ (erase_ssubset hi)) (notMem_erase _ _) hs'
      (f := f) (by rw [insert_erase hi]; exact he) hm
    rwa [insert_erase hi] at h

end System
end AH.Cluster
