module

public import Pairing.Model
import Mathlib.Tactic.Ring

/-! # Counting assignments of actual endpoints by their demanded cells -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

def point (x : C) : C → ℝ := fun y => if x = y then 1 else 0
def profile (l : I → C) := ∑ i, point (l i)

omit [Fintype C] in
theorem profile_at (l : I → C) (y : C) :
    profile l y = (Fintype.card {i // l i = y}:ℝ) := by
  simp [profile,point,Fintype.card_subtype]

def Good (l : I → C) (b : Y → C) (f : I ≃ Y) := ∀ i, l i = b (f i)

omit [Fintype I] [Fintype Y] [Fintype C] in
theorem pair (h : ∀ c, Nonempty ({i // l i = c} ≃ {y // b y = c})) :
    ∃ f, Good l b f := by
  let g (c : C) := Classical.choice (h c)
  let e := ((Equiv.sigmaFiberEquiv l).symm.trans (Equiv.sigmaCongrRight g)).trans
    (Equiv.sigmaFiberEquiv b)
  exact ⟨e,fun i => (g (l i) ⟨i,rfl⟩).property.symm⟩

omit [Fintype C] in
theorem pair_iff : (∃ f, Good l b f) ↔ profile l = profile b := by
  refine ⟨?_,fun h => pair (h := ?_)⟩
  · rintro ⟨f,hf⟩
    exact (sum_congr rfl (fun i _ => congrArg point (hf i))).trans
      (Equiv.sum_comp f (fun y => point (b y)))
  intro c
  have he := congrFun h c
  rw [profile_at,profile_at] at he
  exact ⟨Fintype.equivOfCardEq (Nat.cast_injective (R := ℝ) he)⟩

def number (l : I → C) (b : Y → C) :=
  ∑ f : I ≃ Y, if Good l b f then (1:ℝ) else 0

def copies (I : Type) [Fintype I] (b : Y → C) :=
  if Fintype.card I = Fintype.card Y then number b b else 0

def lineup (f : I ≃ Y) : (I ≃ Y) ≃ (Y ≃ Y) where
  toFun g := f.symm.trans g
  invFun g := f.trans g
  left_inv g := by ext; simp
  right_inv g := by ext; simp

theorem count (l : I → C) (b : Y → C) :
    number l b = if profile l = profile b then copies I b else 0 := by
  split
  · rename_i he
    obtain ⟨f,hf⟩ := pair_iff.mpr he
    rw [copies,ite_eq_left (Fintype.card_congr f),number,number]
    refine Fintype.sum_equiv (lineup f) _ _ fun g => ?_
    have hg : Good l b g ↔ Good b b (lineup f g) := by
      constructor
      · intro h y
        simpa [lineup] using (hf (f.symm y)).symm.trans (h (f.symm y))
      intro h i
      exact (hf i).trans (by simpa [lineup] using h (f i))
    rw [hg]
  rename_i he
  exact sum_eq_zero fun f _ => ite_eq_right fun hf => he (pair_iff.mp ⟨f,hf⟩)

end AH.Tie
