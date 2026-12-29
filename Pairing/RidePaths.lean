module

public import Pairing.RideLong

/-! # Simultaneous disjoint paths through all distinct seeds at one cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable [Fintype σ] {s : κ → σ}

theorem collect_paths (g : Tiled R L A) (hp : Progress A) (hf : filled L A u w Z)
    (hw : R w = none) (hn : cutsApart A u w) (ha : stillAt A u) (hb : stillAt A w)
    (hs : Function.Injective s) (hv : ∀ j, across A (s j) v)
    (hl : ∀ j, (A (s j)).live = true) (hu : u ≤ v) (hv' : v ≤ w)
    (he : ∀ j, enclosed A u w Z (s j)) :
    ∃ (m : κ → ℕ) (f : ∀ j, Fin (m j+2) → σ), Paths A u m f ∧
      ∀ j, TraceTo A u w Z (s j) (m j) (f j) := by
  have ht (j) : during A u w (s j) := ⟨(hv j).1.trans hv',hu.trans_lt (hv j).2⟩
  choose m f h using fun j => enclosed.trace g hp hf (hl j) (he j) (ht j) hw hn
  refine ⟨m,f,⟨fun j => (h j).live,fun _ _ => hp _,fun j => (h j).row,?_,?_,?_⟩,h⟩
  · intro j
    have h₁ := (h j).starts
    obtain ⟨d,hd⟩ := ha _ ((h j).live _) h₁
    rw [across,hd] at h₁
    exact ⟨d,hd,h₁⟩
  · exact fun j => hb _ ((h j).live _) (h j).ends
  intro i j hj
  have hr (k) : Ride A (f k 0) (s k) := by
    obtain ⟨a,hh⟩ := (h k).contains
    exact hh ▸ (h k).row.prefix a
  apply hs
  have h₁ := hr i
  change f i 0 = f j 0 at hj
  rw [hj] at h₁
  exact sameRide.coincide (sameRide.trans g (.inr h₁) (.inl (hr j))) hp (hv i) (hv j)

end AH.Wick.Clock
