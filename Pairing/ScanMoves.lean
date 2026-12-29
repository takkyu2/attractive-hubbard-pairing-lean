module

public import Pairing.CurrentReadout
public import Pairing.ScanEstimate
import Mathlib.Tactic.Positivity

/-! # From neighboring switches in a scan to a moving panel -/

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

variable [Fintype J]

def panelPrice (d K M : ℕ) (E y : ℝ) := M * E * degree d * y^100 / 2 + K

theorem Scan.moving (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1)
    (hd : 48*degree d₀ ≤ Y) (hw : Group.width F M) (hS : duration S (β*scale t U) ≤ E)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2) :
    Beacon.Moving δ t U μ β T 𝒜 L (panelPrice d₀ K M E Y) := by
  have hr := (small_parameters ht hU (dilate_spec ht hU) hn hv hd).2.1
  refine ⟨g.tiled,g.isolated,g.tile_size,g.regular ht hU hβ hg hl hη he hr,
    fun z => (g.capped ht hU hβ hg hl hη he hr z).2,?_⟩
  exact add_le_add (whole_charge ht hβ hU (dilate_spec ht hU) (g.volume hw) hS)
    (Nat.cast_le.mpr g.move_count)

end AH.Census.Group
