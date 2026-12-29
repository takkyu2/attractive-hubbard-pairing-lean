module

public import Pairing.RideSeed

/-! # Every occupied component has a canonical set of steps between sections -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable {m : ℕ} {f : Fin (m+2) → σ}
  (g : Tiled R L A) (hp : Progress A) (r : TraceTo A u w Z i m f)
include g hp r

theorem TraceTo.visits :
    (∃ a, f a = j) ↔ sameRide A i j ∧ during A u w j := by
  obtain ⟨a,ha⟩ := r.contains
  have hh : sameRide A i (f 0) := .inr (ha ▸ r.row.prefix a)
  have hl : sameRide A i (f (Fin.last (m+1))) := .inl (ha ▸ r.row.suffix a)
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨sameRide.trans g hh (.inl (r.row.prefix b)),?_,?_⟩
    · rcases Ride.order (r.row.suffix b) hp with e|e
      · rw [e]; exact r.ends.1
      exact (hp _).le.trans (e.trans r.ends.1)
    rcases Ride.order (r.row.prefix b) hp with e|e
    · rw [← e]; exact r.starts.2
    exact r.starts.2.trans_le (e.trans (hp _).le)
  rintro ⟨h,hz⟩
  apply r.row.complete g hp
  · rcases sameRide.trans g hh.symm h with e|e
    · exact e
    have he := (Ride.order e hp).resolve_right
      (fun e => hz.2.not_ge (e.trans r.starts.1))
    exact he ▸ ReflTransGen.refl
  rcases sameRide.trans g h.symm hl with e|e
  · exact e
  have he := (Ride.order e hp).resolve_right
    (fun e => r.ends.2.not_ge (e.trans hz.1))
  exact he ▸ ReflTransGen.refl

omit g hp r in
theorem seedAt.live (hi : seedAt A v x i) : (A i).live = true := by
  obtain ⟨s,he⟩ := hi.2.1
  rw [he]
  rfl

variable [Fintype σ] {z : κ ↪ X}

omit r in
theorem through_seeds (hf : filled L A u w Z) (hv : R v = none)
    (hw : R w = none) (hn : cutsApart A u w) (ha : stillAt A u) (hb : stillAt A w)
    (hu : u < v) (hv' : v ≤ w) (hz : ∀ j, z j ∈ Z)
    (ho : ∀ j, onSpan R v (z j))
    (he : ∀ j i, seedAt A v (z j) i → enclosed A u w Z i) :
    ∃ (s : κ → σ) (m : κ → ℕ) (f : ∀ j, Fin (m j+2) → σ), Paths A u m f ∧
      ∀ j, seedAt A v (z j) (s j) ∧ TraceTo A u w Z (s j) (m j) (f j) := by
  choose s hs using fun j => (ho j).seed g hv (hf _ _ hu hv' (hz j))
  have hi : Function.Injective s := by
    intro j k hh
    apply z.injective
    rw [← (hs j).2.2,← (hs k).2.2,hh]
  obtain ⟨m,f,p,r⟩ := collect_paths g hp hf hw hn ha hb hi (fun j => (hs j).1)
    (fun j => (hs j).live) hu.le hv' (fun j => he j _ (hs j))
  exact ⟨s,m,f,p,fun j => ⟨hs j,r j⟩⟩

end AH.Wick.Clock
