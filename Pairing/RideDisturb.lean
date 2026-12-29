module

public import Pairing.RideSignal

/-! # A nearby watched move is in the very bin and display reporting the obstruction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝒯" => Tagged e₉ c₉ () S T

variable [Fintype B] {P : Block X I n}
local notation "ℳ" => watched δ S D T L

open Heat.Motion.Passage
variable {b' b'' : B} {x : X} {Y₁ : Finset X} {d₀ : Strip X I (side n)}

omit [Fintype B] in
theorem Tagged.touched (ha : 𝒯 (D b') false s) (hd : 𝒯 (D b') true d)
    (r : Layout S D) (ht : Touches T (D b'') (.move s d)) : b' = b'' := by
  apply of_not_not
  intro hn
  rcases ht with ⟨u,hu,hh⟩|⟨s',hs,u,hu,hh⟩
  · obtain ⟨v,hv,hv'⟩ := hd.started
    change d.lo = pinSlot X I u at hu
    obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
    exact disjoint_left.mp (r.dis b' b'' hn) hv' hh
  refine disjoint_left.mp (r.dis b' b'' hn) ?_ hh
  change s' = s ∨ s' = d at hs
  rcases hs with rfl|rfl
  · exact ha.inside (r.sub _) hu
  exact hd.inside (r.sub _) hu

def visibleMoves (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (G : Finset (Block X I n)) :=
  ∀ z ∈ G, watched δ S D T L z ∧ ∃ a b, z = .move a b

theorem watched.import_move (r : Layout S D) (h₀ : ℳ (.move s d))
    (ht : Touches T (D b') (.move s d)) (hs : (Placed.move s d).leg d₀)
    (hx : innerSite δ Y₁ d₀.site) (hy : Y₁ ⊆ W) :
    𝒯 (D b') false s ∧ 𝒯 (D b') true d ∧ s.site ∈ Y₁ ∧ d.site ∈ Y₁ := by
  obtain ⟨W',_,_,g',⟨i,ha,hd⟩,_⟩ := h₀
  obtain rfl := ha.touched hd r ht
  have hp := ha.near_home hd (g'.read.moves _)
  have he : s.site ∈ Y₁ ∧ d.site ∈ Y₁ := by
    change d₀ = s ∨ d₀ = d at hs
    rcases hs with rfl|rfl
    · exact ⟨hx.1,hx.2 _ hp.1⟩
    exact ⟨hx.2 _ hp.2,hx.1⟩
  exact ⟨ha.restrict_home (r.sub _) (hy he.1),hd.restrict_home (r.sub _) (hy he.2),he⟩

end AH.Census.Group
