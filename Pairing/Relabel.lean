module

public import Pairing.ExcessRow

/-! # Relabeling a tile when its primary links change -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X σ : Type} {n : ℕ} (L H : SqR (Grid n X))

namespace Placed

def relabel : (z : Placed n X) → (z.tile L).Port ≃ (z.tile H).Port
  | quiet s _ => Equiv.refl s.Idx
  | move s d => Equiv.refl (Span.JoinedIdx s d)

variable (z : Placed n X)

theorem relabel_source (i : (z.tile L).Port) : z.source H (z.relabel L H i) = z.source L i := by
  cases z <;> rfl

theorem relabel_target (i : (z.tile L).Port) : z.target H (z.relabel L H i) = z.target L i := by
  cases z <;> rfl

theorem relabel_full : (z.tile H).full = (z.tile L).full := by cases z <;> rfl

theorem relabel_charged : (z.tile H).charged = (z.tile L).charged := by cases z <;> rfl

theorem relabel_shortage (i : (z.tile L).Port) :
    (z.tile H).shortage (z.relabel L H i) = (z.tile L).shortage i := by
  cases z with
  | quiet s p => rfl
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i <;> rfl

theorem relabel_excess (i : (z.tile L).Port) :
    (z.tile H).excess (z.relabel L H i) = (z.tile L).excess i := by
  cases z with
  | quiet s p => rfl
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i <;> rfl

theorem relabel_internal (i : (z.tile L).Port) :
    (z.tile H).internal (z.relabel L H i) ↔ (z.tile L).internal i := by
  cases z with
  | quiet s p => rfl
  | move s d =>
    change Span.JoinedIdx s d at i
    cases i <;> rfl

theorem relabel_order (q : Prop) (i j : (z.tile L).Port) :
    (z.tile H).inOrder q (z.relabel L H i) (z.relabel L H j) ↔
      (z.tile L).inOrder q i j := by cases z <;> rfl

theorem relabel_primary (i j : (z.tile L).Port)
    (he : H (z.source L i) (z.target L j) = L (z.source L i) (z.target L j)) :
    z.primary H (z.relabel L H i) (z.relabel L H j) = z.primary L i j := by
  cases z with
  | quiet s p => rfl
  | move s d =>
    change Span.JoinedIdx s d at i j
    cases i <;> cases j <;> first | rfl | exact he

end Placed

namespace ArrayCore

variable (A : σ → Placed n X)

def recode : Labels L A ≃ Labels H A :=
  Equiv.sigmaCongrRight fun s => (A s).relabel L H

@[simp] theorem recode_fst (i : Labels L A) : (recode L H A i).1 = i.1 := rfl

@[simp] theorem recode_origin (i : Labels L A) :
    origin H A (recode L H A i) = origin L A i :=
  Placed.relabel_source L H (A i.1) _

@[simp] theorem recode_position (i : Labels L A) :
    position H A (recode L H A i) = position L A i :=
  Placed.relabel_target L H (A i.1) _

theorem recode_sync {q : Prop} (i j : Labels L A) (h : sync (pieces L A) i j q) :
    sync (pieces H A) (recode L H A i) (recode L H A j) q := by
  intro s u v hi hj
  obtain ⟨u,rfl⟩ := ((A s).relabel L H).surjective u
  obtain ⟨v,rfl⟩ := ((A s).relabel L H).surjective v
  exact (Placed.relabel_order L H (A s) _ _ _).mpr (h s u v
    ((recode L H A).injective hi) ((recode L H A).injective hj))

variable {L A} {R : Pins n X}

theorem Tiled.recoded (h : Tiled R L A) : Tiled R H A := by
  refine ⟨h.valid,fun i j hn u v => ?_⟩
  obtain ⟨u,rfl⟩ := ((A i).relabel L H).surjective u
  obtain ⟨v,rfl⟩ := ((A j).relabel L H).surjective v
  rw [Placed.relabel_target,Placed.relabel_target]
  exact h.disjoint _ _ hn u v

end ArrayCore
end AH.Wick.Clock
