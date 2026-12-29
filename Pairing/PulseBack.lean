module

public import Pairing.TileCover

/-! # Every physical coupling out of a quiet interval survives -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}

theorem Placed.off (D : Placed n X) (h : (D.tile L).charged = false)
    (i j : (D.tile L).Port) : D.primary L i j = 0 := by
  cases D with
  | quiet s p => rfl
  | move s d => contradiction

namespace ArrayCore
variable [LinearOrder σ] {A : σ → Placed n X}

theorem from_quiet (i j : Labels L A) (hi : (pieces L A i.1).charged = false) :
    remainder L A i j = L (origin L A i) (position L A j) := by
  rw [remainder,Matrix.sub_apply,primary]
  rcases i with ⟨s,i⟩
  rcases j with ⟨d,j⟩
  by_cases he : s = d
  · subst d
    rw [blockDiagonal'_apply_eq,mainAt,Placed.off (L := L) (A s) hi i j,sub_zero]
    rfl
  rw [blockDiagonal'_apply_ne _ _ _ he,sub_zero]
  rfl

theorem Tiled.recover (h : Tiled R L A) (ht : Timed R L) {s d : σ}
    (hs : (pieces L A s).charged = false) (hd : (pieces L A d).charged = false)
    {u v : Grid n X} (hu : (A s).covers u) (hv : (A d).covers v) (he : L u v ≠ 0) :
    ∃ i : Entry L A, i ∈ calm L A ∧ (y L A i).1 = s ∧ (x L A i).1 = d ∧ i.val = u.1 := by
  obtain ⟨h₁,h₂⟩ := ht.localTime _ _ he
  obtain ⟨a,ha⟩ := (Placed.source_iff L (h.valid s) h₂).mp hu
  obtain ⟨b,hb⟩ := (Placed.target_iff L (h.valid d) (v := v) (h₁ ▸ h₂)).mp hv
  have hh : remainder L A ⟨s,a⟩ ⟨d,b⟩ ≠ 0 := by
    rw [from_quiet _ _ hs]
    rw [ha,hb] at he
    exact he
  obtain ⟨i,hi,hj⟩ := retrieve (h.single ht) hh
  change y L A i = ⟨s,a⟩ at hi
  change x L A i = ⟨d,b⟩ at hj
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hj,hi]; exact ⟨hd,hs⟩⟩,
    congrArg Sigma.fst hi,congrArg Sigma.fst hj,?_⟩
  rw [← row_time i,hi,ha]
  rfl

end ArrayCore
end AH.Wick.Clock
