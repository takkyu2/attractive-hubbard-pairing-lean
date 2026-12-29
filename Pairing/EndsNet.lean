module

public import Pairing.BalOne
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Incidences of forced rows inside and outside a selected region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

namespace Ends

variable {σ ι τ : Type} {C D E F : Ends σ} {M N : SqR σ}
  {r c : ι → σ} {r' c' : τ → σ} {χ : σ → ℝ}
open Patch

def port (C : Ends σ) (i j : σ) := ∃ z, C.row z = i ∧ C.col z = j

theorem apply_port (h : Function.Injective C.row) (M : SqR σ) (s : ℝ) (i j : σ) :
    C.put M s i j = M i j + if C.port i j then s else 0 := by
  by_cases hp : C.port i j
  · rw [ite_eq_left hp]
    obtain ⟨z,rfl,rfl⟩ := hp
    rw [put,links_at h,ite_eq_left rfl]
  rw [ite_eq_right hp,add_zero]
  exact of_not_not fun he => hp (links_only he)

theorem unchanged {i j : σ} (h : ¬C.port i j) (M : SqR σ) (s : ℝ) :
    C.put M s i j = M i j := of_not_not fun hn => h (links_only hn)

def sub (C : Ends σ) (r : ι → σ) : Ends σ where
  idx := {z : C.idx // C.row z ∈ Set.range r}
  row z := C.row z.val
  col z := C.col z.val

theorem sub_port (C : Ends σ) (r : ι → σ) (i j : σ) :
    (C.sub r).port i j ↔ C.port i j ∧ i ∈ Set.range r := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨⟨z.val,rfl,rfl⟩,z.property⟩
  rintro ⟨⟨z,rfl,rfl⟩,hz⟩
  exact ⟨⟨z,hz⟩,rfl,rfl⟩

theorem sub_rows (h : Function.Injective C.row) (r : ι → σ) :
    Function.Injective (C.sub r).row :=
  fun _ _ he => Subtype.ext (h he)

theorem sub_pull (h : Function.Injective C.row) (r c : ι → σ) (M : SqR σ) (s : ℝ) :
    (C.put M s).submatrix r c = ((C.sub r).put M s).submatrix r c := by
  ext i j
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,apply_port h,apply_port (sub_rows h r),
    sub_port,and_iff_left (show r i ∈ Set.range r from ⟨_,rfl⟩)]

structure Tied (C D : Ends σ) (r c : ι → σ) (χ : σ → ℝ) : Prop where
  before : Function.Injective C.row
  after : Function.Injective D.row
  closed : ∀ i j, C.port i j ∨ D.port i j → (i ∈ Set.range r ↔ j ∈ Set.range c)
  aligned : ∀ i j, C.port i j ∨ D.port i j → χ i = χ j
  common : ∀ i j, χ i ≠ 0 → (C.port i j ↔ D.port i j)

end Ends
end AH.Wick.Clock
