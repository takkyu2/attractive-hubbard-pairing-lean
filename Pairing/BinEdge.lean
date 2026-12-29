module

public import Pairing.GuardPair

/-! # Separating a visible row by the first and last occupations of a bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I : Type} [AddCommGroup X] {δ : I → X} {x y u v z : X}
    {F G : X → Bool → Prop} {R : X → X → Prop}

def varies (F : X → Bool → Prop) (x : X) := ¬ (F x false ↔ F x true)

/-- The two endpoint samples are occupied on a stationary row. A moving row
has opposite changes on adjacent sites, with no other change next to either. -/
structure BinEdge (δ : I → X) (F : X → Bool → Prop) (x y : X) : Prop where
  start : F x false
  finish : F y true
  off : F x true → x = y
  on_ : F y false → x = y
  near : Photo.adjacent δ x y
  guard : x ≠ y → ∀ a ∈ ({x,y} : Finset X), ∀ b, Photo.adjacent δ a b →
    varies F b → b ∈ ({x,y} : Finset X)

namespace BinEdge
variable (h : BinEdge δ F x y)
include h

theorem before_change (hn : x ≠ y) : varies F x := fun he => hn (h.off (he.mp h.start))

theorem after_change (hn : x ≠ y) : varies F y := fun he => hn (h.on_ (he.mpr h.finish))

theorem change (hn : x ≠ y) (hz : z ∈ ({x,y} : Finset X)) : varies F z := by
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact h.before_change hn
  exact h.after_change hn

theorem active (hz : z ∈ ({x,y} : Finset X)) : ∃ p, F z p := by
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ⟨false,h.start⟩
  exact ⟨true,h.finish⟩

theorem unique (g : BinEdge δ F x v) : y = v := by
  by_cases hy : x = y
  · subst y
    exact g.off h.finish
  by_cases hv : x = v
  · subst v
    exact (h.off g.finish).symm
  have h₁ := h.guard hy x (by simp) v g.near (g.after_change hv)
  simp only [mem_insert,mem_singleton] at h₁
  exact (h₁.resolve_left (Ne.symm hv)).symm

theorem injective (g : BinEdge δ F u y) : x = u := by
  by_cases hx : x = y
  · subst x
    exact (g.on_ h.start).symm
  by_cases hu : u = y
  · subst u
    exact h.on_ g.start
  have h₁ := h.guard hx y (by simp) u (flip_adjacent g.near) (g.before_change hu)
  simp only [mem_insert,mem_singleton] at h₁
  exact (h₁.resolve_right hu).symm

theorem separate (g : BinEdge δ F u v) (hn : x ≠ u) :
    Disjoint ({x,y} : Finset X) ({u,v} : Finset X) := by
  apply disjoint_left.mpr
  intro a ha hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with h₁|h₁
  · exact hn h₁
  · exact hn (h₁.trans (g.on_ (h₁ ▸ h.start)).symm)
  · exact hn ((h.on_ (h₁.symm ▸ g.start)).trans h₁)
  · subst v
    exact hn (h.injective g)

theorem silent (hz : z ∈ ({x,y} : Finset X)) (he : ¬varies F z) : x = y :=
  of_not_not fun hn => he (h.change hn hz)

end BinEdge

end AH.Census.Group.Heat.Motion.Passage
