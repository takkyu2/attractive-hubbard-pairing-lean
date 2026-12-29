module

public import Pairing.CubeWalk
import Mathlib.Tactic.Linarith

/-! # Components meeting two footprints and avoiding the already charged vertices -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

def meets (P B : Finset (Cell n)) := ∃ x ∈ P, x ∈ B

def shared (U D B C : Finset (Cell n)) := U.filter fun x =>
  ∃ P, Island U P ∧ Disjoint D P ∧ meets P B ∧ meets P C ∧ x ∈ P

theorem touched : x ∈ shared U D B C ↔
    ∃ P, Island U P ∧ Disjoint D P ∧ meets P B ∧ meets P C ∧ x ∈ P := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨P,hp,_,_,_,hx⟩ := h
  exact hp.inside hx

theorem partners (h : Island U P) (h' : Island U Q) (hne : P ≠ Q) : Disjoint P Q :=
  disjoint_left.mpr fun _ hx hy => hne (h.eq h' hx hy)

theorem meet_insert : meets P (insert x B) ↔ x ∈ P ∨ meets P B := by
  simp [meets,and_or_left,exists_or]

theorem skip (hx : x ∉ shared U D (insert x B) C) :
    shared U D (insert x B) C ⊆ shared U D B C := by
  intro y hy
  obtain ⟨P,hp,hd,hb,hc,he⟩ := touched.mp hy
  exact touched.mpr ⟨P,hp,hd,(meet_insert.mp hb).resolve_left
    (fun h => hx (touched.mpr ⟨P,hp,hd,hb,hc,h⟩)),hc,he⟩

theorem remove (h : Island U P) (hx : x ∈ P) :
    shared U D (insert x B) C ⊆ P ∪ shared U (D ∪ P) B C := by
  intro y hy
  obtain ⟨Q,hq,hd,hb,hc,he⟩ := touched.mp hy
  by_cases hh : P = Q
  · exact mem_union_left _ (hh ▸ he)
  have hn := partners h hq hh
  exact mem_union_right _ (touched.mpr ⟨Q,hq,disjoint_union_left.mpr ⟨hd,hn⟩,
    (meet_insert.mp hb).resolve_left (disjoint_left.mp hn hx),hc,he⟩)

@[simp] theorem shared_nil (U D C : Finset (Cell n)) : shared U D ∅ C = ∅ := by
  ext x
  simp [touched,meets]

theorem walk_length (h : P ∈ trail x r) (hy : y ∈ P) : gap x y ≤ 16*r := by
  induction r generalizing x P with
  | zero =>
    rw [trail,mem_singleton] at h
    simp [h] at hy
    simp [hy]
  | succ r ih =>
    rw [trail] at h
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp h
    rcases mem_insert.mp hy with rfl|hy
    · simp
    exact (triangle _ a _).trans ((Nat.add_le_add (inside.mp ha) (ih hq hy)).trans (by omega))

theorem linked.close (hp : linked P) (hx : x ∈ P) (hy : y ∈ P) :
    gap x y ≤ 32*P.card :=
  (walk_length (hp.walk hx) hy).trans_eq (by omega)

end AH.Cubic
