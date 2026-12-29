module

public import Pairing.EndsNet
public import Pairing.GroupedLinks

/-! # A change of the internal row enumeration does not change the prescribed openings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

namespace Ends

variable {σ ι τ : Type} {C D : Ends σ}
  {r : ι → σ} {r' : τ → σ}

def colToRow (C : Ends σ) {S : Set σ} (hr : ∀ z, C.col z ∈ S ↔ C.row z ∈ Set.range r') :
    {z : C.idx // C.col z ∈ S} ≃ (C.sub r').idx where
  toFun i := ⟨i.val,(hr i.val).mp i.property⟩
  invFun i := ⟨i.val,(hr i.val).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def indexEquiv (C : Ends σ) (hr : Set.range r = Set.range r') :
    (C.sub r).idx ≃ (C.sub r').idx where
  toFun i := ⟨i.val,hr ▸ i.property⟩
  invFun i := ⟨i.val,hr.symm ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Ends

namespace ArrayCore.Vacancies
variable {X ι τ σ : Type} {n : ℕ} {C : Ends (Grid n X)}
  {r : ι → Grid n X} {r' : τ → Grid n X}
  {M : SqR (Grid n X)} {A : σ → Placed n X} {j : (C.sub r).idx → σ}

theorem reindex (h : Vacancies A M j (C.sub r).row (C.sub r).col)
    (hr : Set.range r = Set.range r') :
    ∃ j', Vacancies A M j' (C.sub r').row (C.sub r').col ∧ Set.range j' = Set.range j := by
  let e := C.indexEquiv hr.symm
  refine ⟨j ∘ e,⟨h.distinct.comp e.injective,fun i => h.gap (e i)⟩,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨e.symm i,congrArg j (e.apply_symm_apply _)⟩

theorem from_columns {S : Set (Grid n X)} {f : {z : C.idx // C.col z ∈ S} → σ}
    (h : Vacancies A M f (fun i => C.row i.val) (fun i => C.col i.val))
    (hr : ∀ z, C.col z ∈ S ↔ C.row z ∈ Set.range r') :
    ∃ j', Vacancies A M j' (C.sub r').row (C.sub r').col ∧ Set.range j' = Set.range f := by
  let e := (C.colToRow hr).symm
  refine ⟨f ∘ e,⟨h.distinct.comp e.injective,fun i => h.gap (e i)⟩,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨e.symm i,congrArg f (e.apply_symm_apply _)⟩

end ArrayCore.Vacancies
end AH.Wick.Clock
