module

public import Pairing.HopExpansion

/-! # Recovering a sparse remainder as a sum of labeled entries -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {ι κ : Type} (D : SqR ι) (time : ι → κ)

def listed (i : κ) := ∃ p q, time p = i ∧ D p q ≠ 0

abbrev Pulse := {i : κ // listed D time i}

def siteY (i : Pulse D time) := i.property.choose
def siteX (i : Pulse D time) := i.property.choose_spec.choose
def valueAt (i : Pulse D time) := D (siteY D time i) (siteX D time i)

theorem moment (i : Pulse D time) : time (siteY D time i) = i.val :=
  i.property.choose_spec.choose_spec.1

theorem valueAt_ne (i : Pulse D time) : valueAt D time i ≠ 0 :=
  i.property.choose_spec.choose_spec.2

def singlePulse := ∀ i j k l, D i j ≠ 0 → D k l ≠ 0 → time i = time k → i = k ∧ j = l

variable {D time} (h : singlePulse D time)
include h

theorem retrieve {i j : ι} (he : D i j ≠ 0) :
    ∃ p : Pulse D time, siteY D time p = i ∧ siteX D time p = j := by
  let p : Pulse D time := ⟨time i,i,j,rfl,he⟩
  exact ⟨p,h _ _ _ _ (valueAt_ne D time p) he (moment D time p)⟩

variable [Fintype κ] [DecidableEq ι]

theorem reinsert (B : SqR ι) :
    insertHops B (siteX D time) (siteY D time) (valueAt D time) = B+D := by
  rw [insertHops]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,gather,Matrix.of_apply]
  by_cases he : D i j = 0
  · rw [he]
    apply sum_eq_zero
    intro p _
    by_cases hi : siteY D time p = i
    · have hj : siteX D time p ≠ j := by
        intro hj
        exact valueAt_ne D time p (by rw [valueAt,hi,hj,he])
      simp [hj]
    simp [hi]
  obtain ⟨p,hy,hx⟩ := retrieve h he
  rw [sum_eq_single p]
  · simp [hy,hx,valueAt]
  · intro q _ hn
    have hh : siteY D time q ≠ i := by
      intro hq
      exact hn (Subtype.ext ((moment D time q).symm.trans
        ((congrArg time (hq.trans hy.symm)).trans (moment D time p))))
    simp [hh]
  simp

end AH.Wick.Clock
