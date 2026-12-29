module

public import Pairing.DiffPins
import Mathlib.Tactic.Linarith

/-! # Circulation and the negative cycle obstruction to integer differences -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Potential
open Function

variable {X E : Type} {x y z : X} {a : E} {S T : Finset E}
  {d : E → ℤ} {f : X → ℤ} {P : X → Prop}

namespace Graph
variable {H : Graph X E} {Q : E → Prop} {g : X → ℤ}

theorem Trail.gradient (h : H.Trail Q y x S) (f : X → ℤ) :
    ∑ e ∈ S, (f (H.src e) - f (H.dst e)) = f x - f y := by
  induction h with
  | nil => simp
  | @cons a S ha _ _ hn ih =>
    rw [sum_insert (fun h => hn a h rfl),ih]
    omega

theorem Trail.propagate (h : H.Trail Q y x S) (hP : ∀ a ∈ S, P (H.src a) → P (H.dst a))
    (hx : P x) : P y ∧ ∀ a ∈ S, P (H.src a) ∧ P (H.dst a) := by
  induction h with
  | nil => exact ⟨hx,by simp⟩
  | @cons a S _ _ _ _ ih =>
    have hd := hP a (mem_insert_self _ _) hx
    obtain ⟨hy,he⟩ := ih (fun b hb => hP b (mem_insert_of_mem hb)) hd
    refine ⟨hy,fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨hx,hd⟩
    exact he b hb

def Circuit (H : Graph X E) (S : Finset E) :=
  ∃ (a : E) (T : Finset E) (Q : E → Prop), H.Trail Q (H.src a) (H.dst a) T ∧ S = insert a T

theorem Circuit.gradient (h : H.Circuit S) (f : X → ℤ) :
    ∑ e ∈ S, (f (H.src e) - f (H.dst e)) = 0 := by
  obtain ⟨a,T,_,hT,rfl⟩ := h
  rw [sum_insert (fun ha => hT.no_end a ha rfl),hT.gradient]
  omega

theorem fit_or_cycle [Fintype E] (H : Graph X E) (d : E → ℤ) :
    (∃ f, H.fits d f) ∨ ∃ S, H.Circuit S ∧ ∑ e ∈ S, d e < 0 := by
  obtain ⟨f,hf⟩ := H.best d (fun _ => False) (fun _ => 0)
  by_cases h : H.fits d f
  · exact .inl ⟨f,h⟩
  unfold fits at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hr : H.reaches (H.tight d f) (H.dst a) (H.src a) := by
    by_contra hn
    obtain ⟨_,he,_⟩ := hf.upstream (sub_pos.mpr ha) hn
    exact he
  obtain ⟨T,hT⟩ := hr
  refine .inr ⟨_,⟨a,T,_,hT,rfl⟩,?_⟩
  rw [sum_insert (fun he => hT.no_end a he rfl)]
  linarith [hT.tight_cost]

end Graph
end AH.Potential
