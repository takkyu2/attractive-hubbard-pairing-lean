module

public import Pairing.PhysicalTile

/-! # Disjointness and isolation follow from the observed sequence of moves -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

open Wick.Clock.ArrayCore

abbrev Deck (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) :=
  {z : Block X I n // availableBlock e F c S D T L z}

def display (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) :
    Deck e I F c S D T L → Block X I n := Subtype.val

structure Scan [Fintype B] (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (K L h : ℕ) : Prop where
  simple : Simple δ
  layout : Layout S D
  read : ordinary e δ F c D (projected e S T) K L h

variable {s d s' d' : Strip X I (side n)}

theorem tag_stage (ha : Tagged e F c S T b false s) (hd : Tagged e F c S T b true d)
    (hs : b.indices ⊆ S) {v : Fin (side n)} {x : X}
    (hv : (v,x) ∈ foot I T (.move s d)) : Wire.zIndex n v ∈ b.indices := by
  rw [move_foot,quiet_foot,quiet_foot,mem_union] at hv
  rcases hv with hv|hv
  · obtain ⟨_,hu,he⟩ := mem_image.mp hv
    obtain ⟨rfl,_⟩ := Prod.mk.inj he
    exact ha.inside hs hu
  obtain ⟨_,hu,he⟩ := mem_image.mp hv
  obtain ⟨rfl,_⟩ := Prod.mk.inj he
  exact hd.inside hs hu

variable [Fintype B] (g : Scan e δ F c S D T K L h)
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
include g

theorem Scan.valid (z : 𝒟) : (𝒜 z).valid Φ₀ := by
  rcases z with ⟨z,hz⟩
  cases z with
  | quiet s p => exact hz.1
  | move s d =>
    obtain ⟨i,ha,hd⟩ := hz
    exact ha.valid hd (g.layout.sub i) (g.read.moves i) g.simple

theorem Scan.alone {i : B} (ha : Tagged e F c S T (D i) false s)
    (hd : Tagged e F c S T (D i) true d)
    (ha' : Tagged e F c S T (D i) false s')
    (hd' : Tagged e F c S T (D i) true d') :
    Placed.move s d = .move s' d' := by
  rw [ha.unique (g.read.moves i) ha',hd.unique (g.read.moves i) hd']

theorem Scan.tiled : Tiled Φ₀ Λ 𝒜 := by
  refine ⟨g.valid,?_⟩
  intro z w hn i j he
  apply hn
  apply Subtype.ext
  change 𝒜 z = 𝒜 w
  rcases Placed.collision (g.valid z) (g.valid w) he with hh|⟨s,d,s',d',hz,hw,hc⟩
  · exact hh
  have hv : availableBlock e F c S D T L (.move s d) := hz ▸ (show availableBlock e F c S D T L (𝒜 z) from z.property)
  have hv' : availableBlock e F c S D T L (.move s' d') := hw ▸ (show availableBlock e F c S D T L (𝒜 w) from w.property)
  obtain ⟨u,ha,hb⟩ := hv
  obtain ⟨v,ha',hb'⟩ := hv'
  have huv : u = v := by
    rcases hc with rfl|rfl
    · exact ha.bin g.layout ha'
    exact hb.bin g.layout hb'
  subst v
  rw [hz,hw]
  exact g.alone ha hb ha' hb'

theorem Scan.isolated : Panel.isolated δ T 𝒜 := by
  intro z w s d s' d' hz hw u a hy hx
  have hv : availableBlock e F c S D T L (.move s d) := hz ▸ (show availableBlock e F c S D T L (𝒜 z) from z.property)
  have hv' : availableBlock e F c S D T L (.move s' d') := hw ▸ (show availableBlock e F c S D T L (𝒜 w) from w.property)
  obtain ⟨i,ha,hb⟩ := hv
  obtain ⟨j,ha',hb'⟩ := hv'
  have hh := tag_stage (v := u) (x := src δ a) ha hb (g.layout.sub i) (by rw [move_foot]; exact mem_union_left _ hy)
  have hh' := tag_stage (v := u) (x := dst δ a) ha' hb' (g.layout.sub j) (by rw [move_foot]; exact mem_union_right _ hx)
  have he : i = j := of_not_not fun hn => disjoint_left.mp (g.layout.dis i j hn) hh hh'
  subst j
  exact Subtype.ext (hz.trans ((g.alone ha hb ha' hb').trans hw.symm))

end AH.Census.Group
