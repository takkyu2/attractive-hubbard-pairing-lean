module

public import Pairing.Tracks
import Mathlib.Tactic.Linarith

/-! # Continuation at a time slice, a hop or a prescribed insertion -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wire

variable {n : ℕ} {X I W : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype W]
  {r : Rays n X W} {δ : I → X} {H : Finset (Edge n X I W)} {q : Node n X → ℝ}
  (h : Traffic r δ H q)
local notation "E" => Edge n X I W
local notation "L" => net r δ

def proceeds (r : Rays n X W) (δ : I → X) (F : Finset E) (i : E) :=
  ∃ j ∈ F, src r j = dst r δ i ∧ (j ∈ initialSet n X I W ∨ j ∈ choices r δ i)

include h
theorem next_horizontal (z : Node n X) (s : Bool) {j : E} (hj : j ∈ H)
    (he : src r j = dst r δ (vert z s)) :
    proceeds r δ (tracks H q) (vert z s) := by
  refine ⟨j,original hj,he,?_⟩
  rcases j with ⟨y,l⟩|⟨y,l⟩|j
  · exact False.elim (h.only _ hj)
  · change y = _ at he
    subst y
    exact .inr (mem_insert_of_mem (side_mem ..))
  exact .inl (jump_mem ..)

theorem continue_vertical (z : Node n X) (s : Bool) (hi : vert z s ∈ tracks H q) :
    proceeds r δ (tracks H q) (vert z s) := by
  let y := dst r δ (vert z s)
  have he : vert z s = (enter y s : E) := (enter_dst r δ z s).symm
  rw [he] at hi
  rcases h.rest y with e|⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
  · refine ⟨leave y s,?_,src_leave r y s,.inr (mem_insert_self ..)⟩
    cases s
    · exact (vert_mem h y false).mpr (e.trans ((vert_mem h (prev y) false).mp hi))
    exact (vert_mem h (prev y) true).mpr (e.symm.trans ((vert_mem h y true).mp hi))
  · have ej := h.hit j hj
    rw [hj'] at ej
    cases s
    · have hh : q (prev y) = 1 := (vert_mem h (prev y) false).mp hi
      linarith only [hh,ej,(extremes h y).2]
    have hh : q y = -1 := (vert_mem h y true).mp hi
    linarith only [hh,ej,(extremes h (prev y)).1]
  exact next_horizontal h z s hj hj'

theorem continue_horizontal {i : E} (hi : i ∈ H) :
    proceeds r δ (tracks H q) i := by
  let y := dst r δ i
  have he : q y - q (prev y) = 1 := h.hit i hi
  have hf : q y = 1 ∨ q (prev y) = -1 := by
    rcases h.values y with e|e|e <;> first | right; linarith only [e,he,(extremes h (prev y)).1] | exact .inl e
  have hc : choices r δ i = {leave y false,leave y true} := by
    rcases i with i|i
    · exact False.elim (h.only _ hi)
    rfl
  rcases hf with e|e
  · exact ⟨leave y false,(vert_mem h y false).mpr e,src_leave ..,.inr (hc.symm ▸ mem_insert_self ..)⟩
  refine ⟨leave y true,(vert_mem h (prev y) true).mpr e,src_leave ..,.inr ?_⟩
  rw [hc]
  exact mem_insert_of_mem (mem_singleton_self _)

theorem valid : Valid L (initialSet n X I W) (tracks H q) := by
  refine ⟨flow_inj h,flow_inj' h,?_⟩
  rintro (⟨z,s⟩|i) hi
  · exact continue_vertical h z s hi
  exact continue_horizontal h ((horizontal_mem (i := .inr i) trivial).mp hi)

end AH.Wire
