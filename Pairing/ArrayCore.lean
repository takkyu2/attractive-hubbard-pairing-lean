module

public import Pairing.Placed

/-! # Restriction to any disjoint system of physical tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock

namespace ArrayCore
open GibbsTrace

variable {n : ℕ} {X σ : Type}
  (R : Pins n X) (L : SqR (Grid n X)) (A : σ → Placed n X)

def pieces (s : σ) := (A s).tile L
abbrev Labels := Ports (pieces L A)
def origin (i : Labels L A) := (A i.1).source L i.2
def position (i : Labels L A) := (A i.1).target L i.2
def pulled (D : SqR (Grid n X)) := D.submatrix (origin L A) (position L A)

structure Tiled : Prop where
  valid : ∀ s, (A s).valid R
  disjoint : ∀ s t, s ≠ t → ∀ i j, (A s).target L i ≠ (A t).target L j

variable {R L A} (h : Tiled R L A)
include h

theorem Tiled.column_inj : Function.Injective (position L A) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ he
  by_cases hh : s = t
  · subst t
    have : i = j := Placed.target_inj L (h.valid s) he
    subst j
    rfl
  exact (h.disjoint _ _ hh _ _ he).elim

theorem Tiled.left {v : Grid n X} (hv : ∀ j, position L A j ≠ v)
    (i : Labels L A) : backbone R (origin L A i) v = 0 :=
  Placed.shield L (h.valid i.1) i.2 v fun j => hv ⟨i.1,j⟩

theorem Tiled.right {u : Grid n X} (hu : ∀ i, origin L A i ≠ u)
    (j : Labels L A) : backbone R u (position L A j) = 0 :=
  Placed.shield' L (h.valid j.1) j.2 u fun i => hu ⟨j.1,i⟩

variable [LinearOrder σ] (L A)

def mainAt (s : σ) : SqR (pieces L A s).Port := (A s).primary L
def primary : SqR (Labels L A) := blockDiagonal' (mainAt L A)
def remainder : SqR (Labels L A) := pulled L A L - primary L A

variable {L A}

theorem Tiled.core [Fintype σ] :
    pulled L A (backbone R) + primary L A = basic (pieces L A) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases hh : s = t
  · subst t
    simp only [Matrix.add_apply,primary,basic,Matrix.blockDiagonal'_apply_eq]
    exact congrArg (fun M => M i j) (Placed.core_eq L (h.valid s))
  simp only [Matrix.add_apply,primary,basic,Matrix.blockDiagonal'_apply_ne _ _ _ hh,add_zero]
  exact Placed.shield L (h.valid s) i _ fun k => h.disjoint _ _ hh k j

theorem Tiled.total [Fintype σ] :
    pulled L A (backbone R + L) = basic (pieces L A) + remainder L A := by
  rw [← h.core,remainder,add_assoc,add_comm (primary L A),sub_add_cancel]
  rfl

end ArrayCore
end AH.Wick.Clock
