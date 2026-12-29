module

public import Pairing.Relabel

/-! # Arbitrary changes of links internal to a directed tile preserve every residual link -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {L H : SqR (Grid n X)}
  {R : Pins n X} {A : σ → Placed n X}

namespace ArrayCore

def inMove (A : σ → Placed n X) (u v : Grid n X) :=
  ∃ z s d, A z = .move s d ∧ (∃ i, s.pos i = u) ∧ ∃ j, d.pos j = v

def PrimaryChange (A : σ → Placed n X) (L H : SqR (Grid n X)) :=
  ∀ u v, H u v ≠ L u v → inMove A u v

theorem PrimaryChange.flip (g : PrimaryChange A L H) : PrimaryChange A H L :=
  fun _ _ h => g _ _ h.symm

theorem inMove.locate {u v : Grid n X} (hh : inMove A u v) (_h : Tiled R L A) :
    ∃ i j : Labels L A, origin L A i = u ∧ position L A j = v ∧
      i.1 = j.1 ∧ (pieces L A i.1).excess i.2 = true ∧ (pieces L A j.1).shortage j.2 = true := by
  obtain ⟨z,s,d,hz,⟨i,rfl⟩,j,rfl⟩ := hh
  have he : ∃ i' j' : ((A z).tile L).Port, (A z).source L i' = s.pos i ∧
      (A z).target L j' = d.pos j ∧ ((A z).tile L).excess i' = true ∧
      ((A z).tile L).shortage j' = true := by
    rw [hz]
    exact ⟨Sum.inl i,Sum.inr j,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,ha,hb,hc⟩ := he
  exact ⟨⟨z,a⟩,⟨z,b⟩,ha,hb,rfl,hc⟩

variable [LinearOrder σ]

theorem Tiled.no_remainder (h : Tiled R L A) {i j : Labels L A}
    (hh : inMove A (origin L A i) (position L A j)) : remainder L A i j = 0 := by
  obtain ⟨u,v,hu,hv,he,hx,hn⟩ := hh.locate h
  obtain rfl := h.row_inj hu
  obtain rfl := h.column_inj hv
  by_contra he'
  exact cross_charges he' hx hn he

theorem PrimaryChange.fixed (g : PrimaryChange A L H) (h : Tiled R L A)
    (i j : Labels L A) :
    remainder H A (recode L H A i) (recode L H A j) = remainder L A i j := by
  by_cases he : H (origin L A i) (position L A j) = L (origin L A i) (position L A j)
  · rw [remainder,remainder,Matrix.sub_apply,Matrix.sub_apply]
    simp only [pulled,Matrix.submatrix_apply,recode_origin,recode_position,he]
    congr 1
    rcases i with ⟨s,i⟩
    rcases j with ⟨t,j⟩
    change primary H A ⟨s,(A s).relabel L H i⟩ ⟨t,(A t).relabel L H j⟩ =
      primary L A ⟨s,i⟩ ⟨t,j⟩
    by_cases ht : s = t
    · subst t
      erw [primary,primary,blockDiagonal'_apply_eq,blockDiagonal'_apply_eq]
      exact Placed.relabel_primary L H _ i j he
    erw [primary,primary,blockDiagonal'_apply_ne _ _ _ ht,blockDiagonal'_apply_ne _ _ _ ht]
  rw [h.no_remainder (g _ _ he)]
  apply (h.recoded H).no_remainder
  rw [recode_origin,recode_position]
  exact g _ _ he

end ArrayCore
end AH.Wick.Clock
