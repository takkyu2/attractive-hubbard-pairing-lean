module

public import Pairing.RideOverlap

/-! # Consistency of moving tiles on the inner part of overlapping spatial scans -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

def innerSite (δ : I → X) (W : Finset X) (x : X) :=
  x ∈ W ∧ ∀ y, nextTo δ x y → y ∈ W

def watched (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (P : Block X I n) :=
  ∃ (W : Finset X) (K h : ℕ),
    Scan (Parcel.home W) δ (fun _ => ()) () S D T K L h ∧
    availableBlock (Parcel.home W) (fun _ => ()) () S D T L P ∧
    innerSite δ W P.enters.2 ∧ innerSite δ W P.leaves.2

local notation "ℳ" => watched δ S D T L

theorem watched.sole (ha : ℳ (.move s d)) (hb : ℳ (.move s' d'))
    (he : s = s' ∨ d = d') : Placed.move s d = Placed.move s' d' := by
  obtain ⟨W,_,_,g,⟨i,hs,hd⟩,hu,hv⟩ := ha
  obtain ⟨W',_,_,g',⟨j,hs',hd'⟩,_⟩ := hb
  have hx := hs'.near_home hd' (g'.read.moves j)
  have ht : s'.site ∈ W ∧ d'.site ∈ W := by
    rcases he with rfl|rfl
    · exact ⟨hv.1,hv.2 _ hx.1⟩
    exact ⟨hu.2 _ hx.2,hu.1⟩
  have hs'' := hs'.restrict_home (g.layout.sub j) ht.1
  have hd'' := hd'.restrict_home (g.layout.sub j) ht.2
  have hi : i = j := by
    rcases he with rfl|rfl
    · exact hs.bin g.layout hs''
    exact hd.bin g.layout hd''
  subst j
  exact g.alone hs hd hs'' hd''

end AH.Census.Group
