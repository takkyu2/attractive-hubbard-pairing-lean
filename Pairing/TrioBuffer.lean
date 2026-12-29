module

public import Pairing.TrioInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The time halo is strictly inside the two outer cuts, including arbitrary fine slots -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ℓ₀" => (runLength A)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

variable {c d r s : ℕ}

variable {w : ℕ}
local notation "𝔻₃" => (flank A a)

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕋₇" => v₀.start.row
local notation "𝕋₉" => v₀.finish.row

open Heat.Motion Heat.Motion.Passage
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
local notation "𝕡₀" => (pinSlot X I)

open Sweep.Beacon Table.Recorder
variable {ν₀ : Stamp (side n) (Sweep.width X I)} {j' j'' : Coord m}
local notation "𝕡₄" => (stripTimes m k (Fin.val 𝕋₇) (Fin.val 𝕋₉))
local notation "𝕡₅" => (stripTimes m k F.offset (F.offset+p*F.period-1))
local notation "𝕡₇" => (F.offset/k)
local notation "𝕡₉" => (𝕡₀ 𝓛₁)
local notation "𝕢₀" => (𝕡₀ 𝓡₁)

include z in
theorem Views.halo (hf : 𝓐₁) (hr : r+3 ≤ 𝔻₃) (hj : j' ∈ 𝕡₄)
    (hd : rad (bandOf m k ν₀-j') < r) : 𝕡₉ < ν₀ ∧ ν₀ < 𝕢₀ := by
  have h := v₀.nearby z hf hr hj hd
  rw [band_val z.mesh z.pos] at h
  have hm : Monotone (stageAt (N := side n) (a := Sweep.width X I)) :=
    fun _ _ hv => Nat.div_le_div_right (Nat.sub_le_sub_right hv 1)
  constructor
  · by_contra! hs
    have hh := hm hs
    rw [pinSlot,stage_clock] at hh
    exact h.1.not_ge (Nat.div_le_div_right hh)
  by_contra! hs
  have hh := hm hs
  rw [pinSlot,stage_clock] at hh
  exact h.2.not_ge (Nat.div_le_div_right hh)

omit [Fintype X] [Fintype I] [AddCommGroup X] in
include z in
theorem Aligned.band_count : (𝕡₅).card ≤ ℓ₀+1 := by
  refine le_trans ?_ z.rows
  have h : (𝕡₅).card ≤ (Icc (𝕡₇) ((F.offset+p*F.period-1)/k)).card :=
    card_le_card_of_injOn ZMod.val (fun _ hj => mem_Icc.mpr (mem_filter.mp hj).2)
      (ZMod.val_injective _).injOn
  simpa only [strips,Nat.card_Icc] using h

end AH.Census.Group.Trio
