module

public import Pairing.CatalogSize
public import Pairing.Quantitative
import Mathlib.Tactic.Positivity

/-! # An absolute log estimate on each selected submatrix of a prepared record -/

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

variable [Fintype B] (g : Scan e δ F c S D T K L h)
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "ΠD" => pieces Λ 𝒜

local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

variable {ν E : ℝ} {M : ℕ}

include g

theorem Scan.capped (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2)
    (hu : 12/Y^99 ≤ 1) (z : 𝒟) :
    Piece.regular (Y^51) (ΠD z) ∧ (ΠD z).volume ≤ 1 := by
  rcases z with ⟨z,hz⟩
  cases z with
  | quiet s p => exact ⟨trivial,le_rfl⟩
  | move s d =>
    obtain ⟨i,ha,hd⟩ := hz
    exact ha.regular hd (g.layout.sub i) (g.read.moves i) g.simple (g.read.pins i)
      ht hβ hU hg hl hη he hu

theorem Scan.regular (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2)
    (hu : 12/Y^99 ≤ 1) (z : 𝒟) :
    Piece.regular (Y^51) (ΠD z) := (g.capped ht hU hβ hg hl hη he hu z).1

variable [Fintype J]

set_option maxHeartbeats 800000 in
theorem Scan.estimate (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hd : 48*degree d₀ ≤ Y) (hw : Group.width F M) (hS : duration S (β*scale t U) ≤ E)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2) (a : I) :
    faithful δ t U μ β T 𝒜 a (accuracy d₀ K M E Y) :=
  quantitative rfl g.tiled g.simple g.isolated ht hU hβ hn hv hμ hd (g.volume hw) hS hg
    g.tile_size g.move_count (g.regular ht hU hβ hg hl hη he) a

end AH.Census.Group
