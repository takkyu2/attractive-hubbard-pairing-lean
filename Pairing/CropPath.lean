module

public import Pairing.CropBounds

/-! # A single path with prescribed initial and final moving tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable [Fintype σ]

theorem Guarded.path (g : Tiled R L A) (hp : Progress A) (hf : filled L A u w Z)
    (hw : R w = none) (hn : cutsApart A u w) (ha : stillAt A u) (hb : stillAt A w)
    (h : Guarded A u w i j) (hl : (A i).live = true) (hz : withinSites A Z i j) :
    ∃ (m : Unit → ℕ) (f : ∀ a, Fin (m a+2) → σ), Paths A u m f ∧
      (∀ a, TraceTo A u w Z i (m a) (f a)) ∧
      (∀ a, (A (Paths.start f a)).enters.2 = (A i).enters.2) ∧
      (∀ a, (A (Paths.finish f a)).leaves.2 = (A j).leaves.2) ∧
      i ∈ Paths.used f ∧ j ∈ Paths.used f := by
  obtain ⟨k,r,t⟩ := enclosed.trace g hp hf hl (h.enclosed hp g hz) h.early hw hn
  obtain ⟨s,hs⟩ := ha _ (t.live _) t.starts
  obtain ⟨h₁,h₂,b,hb'⟩ := h.endpoints hp g t
  obtain ⟨a,ha'⟩ := t.contains
  have h₀ := t.starts
  rw [across,hs] at h₀
  let f (_ : Unit) := r
  exact ⟨fun _ => k,f,⟨fun _ => t.live,fun _ _ => hp _,fun _ => t.row,
    fun _ => ⟨s,hs,h₀⟩,fun _ => hb _ (t.live _) t.ends,fun _ _ _ => Subsingleton.elim ..⟩,
    fun _ => t,fun _ => h₁,fun _ => h₂,
    ha' ▸ Paths.uses (v := f) () a,hb' ▸ Paths.uses (v := f) () b⟩

end AH.Wick.Clock
