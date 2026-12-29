module

public import Pairing.DiffCycle
import Mathlib.Tactic.Ring

/-! # A circuit visits each departure vertex once and telescopes over real heights -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Potential
open Function

variable {X E : Type} {x y z : X} {a : E} {S T : Finset E}
  {d : E → ℤ} {f : X → ℤ} {P : X → Prop}

namespace Graph
variable {H : Graph X E} {Q : E → Prop} {g : X → ℤ}

theorem Trail.unique (h : H.Trail Q y x S) :
    ∀ a ∈ S, ∀ b ∈ S, H.src a = H.src b → a = b := by
  induction h with
  | nil => simp
  | @cons c T _ _ _ hn ih =>
    intro a ha b hb he
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact False.elim (hn b hb' he.symm)
    · exact False.elim (hn a ha' he)
    exact ih a ha' b hb' he

theorem Circuit.unique (h : H.Circuit S) : Set.InjOn H.src S := by
  obtain ⟨c,T,q,ht,rfl⟩ := h
  intro a ha b hb he
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · rfl
  · exact False.elim (ht.no_end b hb' he.symm)
  · exact False.elim (ht.no_end a ha' he)
  exact ht.unique a ha' b hb' he

theorem Trail.real (h : H.Trail Q y x S) (f : X → ℝ) :
    ∑ e ∈ S, (f (H.src e) - f (H.dst e)) = f x - f y := by
  induction h with
  | nil => simp
  | @cons a S ha _ _ hn ih =>
    rw [sum_insert (fun h => hn a h rfl),ih]
    ring

theorem Circuit.real (h : H.Circuit S) (f : X → ℝ) :
    ∑ e ∈ S, (f (H.src e) - f (H.dst e)) = 0 := by
  obtain ⟨a,T,_,hT,rfl⟩ := h
  rw [sum_insert (fun ha => hT.no_end a ha rfl),hT.real]
  ring

end Graph
end AH.Potential
