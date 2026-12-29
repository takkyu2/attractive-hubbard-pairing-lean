module

public import Pairing.ArrayCore
public import Pairing.PlacedSupport
public import Pairing.SingleSlot

/-! # From the physical remainder to the ordered list of residual hops -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.ArrayCore
open GibbsTrace

variable {n : ℕ} {X σ : Type} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}

theorem Tiled.row_inj (h : Tiled R L A) : Function.Injective (origin L A) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ he
  change (A s).source L i = (A t).source L j at he
  by_cases hh : s = t
  · subst t
    have : i = j := Placed.source_inj L (h.valid s) he
    subst j
    rfl
  obtain ⟨k,hk⟩ := Placed.witness L (h.valid s) i
  rw [he] at hk
  exact (hk (Placed.shield L (h.valid t) j _ (fun l => h.disjoint t s (Ne.symm hh) l k))).elim

variable [LinearOrder σ]

theorem retained (i j : Labels L A) (he : remainder L A i j ≠ 0) :
    remainder L A i j = L (origin L A i) (position L A j) := by
  have hh : primary L A i j = 0 ∨ primary L A i j = pulled L A L i j := by
    rcases i with ⟨s,i⟩
    rcases j with ⟨t,j⟩
    by_cases h : s = t
    · subst t
      rw [primary,blockDiagonal'_apply_eq]
      exact Placed.selected L (A s) i j
    exact Or.inl (by rw [primary,blockDiagonal'_apply_ne _ _ _ h])
  rcases hh with hh|hh
  · rw [remainder,Matrix.sub_apply,hh,sub_zero]
    rfl
  exact (he (by rw [remainder,Matrix.sub_apply,hh,sub_self])).elim

theorem persists {i j : Labels L A} (he : remainder L A i j ≠ 0) :
    L (origin L A i) (position L A j) ≠ 0 := (retained i j he) ▸ he

variable (L A)

def time (i : Labels L A) := (origin L A i).1
abbrev Entry := Pulse (remainder L A) (time L A)
def x (i : Entry L A) := siteX (remainder L A) (time L A) i
def y (i : Entry L A) := siteY (remainder L A) (time L A) i
def w (i : Entry L A) := valueAt (remainder L A) (time L A) i

theorem weight_ne (i : Entry L A) : w L A i ≠ 0 := valueAt_ne _ _ _
theorem actual (i : Entry L A) :
    w L A i = L (origin L A (y L A i)) (position L A (x L A i)) :=
  retained _ _ (valueAt_ne _ _ i)

variable {L A}

theorem Tiled.single (h : Tiled R L A) (ht : Timed R L) :
    singlePulse (remainder L A) (time L A) := by
  intro i j k l hi hk he
  have hv := ht.single _ _ _ _ (persists hi) (persists hk) he
  exact ⟨h.row_inj hv.1,h.column_inj hv.2⟩

theorem Tiled.listed [Fintype σ] (h : Tiled R L A) (ht : Timed R L) :
    pulled L A (backbone R + L) = interior (pieces L A) (x L A) (y L A) (w L A) := by
  rw [h.total,← reinsert (h.single ht)]
  unfold interior x y w
  congr 1

end AH.Wick.Clock.ArrayCore
