module

public import Pairing.BinEdge

/-! # Isolated transitions commute with removing and installing disjoint rows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I : Type} [AddCommGroup X] {δ : I → X} {x y u v z : X}
    {F G : X → Bool → Prop} {R : X → X → Prop}

def coveredAt (R : X → X → Prop) (x : X) :=
  ∃ u v, R u v ∧ x ∈ ({u,v} : Finset X)

/-- G is the record with rows R removed. -/
structure BinPeel (δ : I → X) (F G : X → Bool → Prop) (R : X → X → Prop) : Prop where
  rows : ∀ u v, R u v → BinEdge δ F u v
  blank : ∀ x, coveredAt R x → ∀ p, ¬G x p
  same : ∀ x, ¬coveredAt R x → F x = G x

theorem BinEdge.transfer (h : BinEdge δ F x y)
    (he : ∀ z ∈ ({x,y} : Finset X), F z = G z)
    (ha : x ≠ y → ∀ a ∈ ({x,y} : Finset X), ∀ b, Photo.adjacent δ a b →
      varies G b → varies F b) : BinEdge δ G x y := by
  have hx := he x (by simp)
  have hy := he y (by simp)
  exact ⟨hx ▸ h.start,hy ▸ h.finish,fun hg => h.off (hx.symm ▸ hg),
    fun hg => h.on_ (hy.symm ▸ hg),h.near,
    fun hn a ha' b hb hg => h.guard hn a ha' b hb (ha hn a ha' b hb hg)⟩

namespace BinPeel
variable (h : BinPeel δ F G R)
include h

theorem visible (hv : ∃ p, G z p) : ¬coveredAt R z := by
  obtain ⟨p,hp⟩ := hv
  exact fun hz => h.blank z hz p hp

theorem varies_base (hv : varies G z) : ¬coveredAt R z := by
  intro hz
  exact hv ⟨fun a => (h.blank _ hz _ a).elim,fun a => (h.blank _ hz _ a).elim⟩

theorem foreign (ha : BinEdge δ F x y) (hs : ∀ u v, R u v → x ≠ u)
    (hz : z ∈ ({x,y} : Finset X)) : ¬coveredAt R z := by
  rintro ⟨u,v,hg,hv⟩
  exact disjoint_left.mp (ha.separate (h.rows u v hg) (hs u v hg)) hz hv

theorem remove (ha : BinEdge δ F x y) (hs : ∀ u v, R u v → x ≠ u) :
    BinEdge δ G x y := by
  apply ha.transfer (fun _ hz => h.same _ (h.foreign ha hs hz))
  intro _ _ _ b _ hb
  rwa [varies,h.same _ (h.varies_base hb)]

theorem install (ha : BinEdge δ G x y) : BinEdge δ F x y := by
  have hs (z : X) (hz : z ∈ ({x,y} : Finset X)) := h.visible (ha.active hz)
  apply ha.transfer (fun _ hz => (h.same _ (hs _ hz)).symm)
  intro hn a ha' b hb hv
  by_cases hh : coveredAt R b
  · obtain ⟨u,v,hr,hb'⟩ := hh
    have gu := h.rows _ _ hr
    have hu : u ≠ v := by
      rintro rfl
      simp at hb'
      subst b
      exact hv ⟨fun _ => gu.finish,fun _ => gu.start⟩
    have hv' : varies F a := by
      rw [varies,h.same _ (hs _ ha')]
      exact ha.change hn ha'
    exact (hs _ ha' ⟨u,v,hr,gu.guard hu b hb' a (flip_adjacent hb) hv'⟩).elim
  rwa [varies,← h.same b hh]

end BinPeel

end AH.Census.Group.Heat.Motion.Passage
