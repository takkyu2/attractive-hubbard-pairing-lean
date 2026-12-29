module

public import Pairing.TrioPin
public import Pairing.SlabMask
public import Pairing.ShieldDates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical coarse labels on the observation interval and on the full slab -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓢₇" => F.full.indices

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}

variable {c d r s : ℕ}

variable {w : ℕ}
local notation "𝔻₃" => (flank A a)

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕋₇" => v₀.start.row
local notation "𝕋₈" => v₀.middle.row
local notation "𝕋₉" => v₀.finish.row

open Heat.Motion Heat.Motion.Passage
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
local notation "𝕡₀" => (pinSlot X I)
local notation "𝕡₁" => (𝕡₀ 𝕋₇)
local notation "𝕡₂" => (𝕡₀ 𝕋₈)
local notation "𝕡₃" => (𝕡₀ 𝕋₉)

local notation "𝔽₀" => ((F.portion (And.left (Views.lengths z v₀))))
local notation "𝔽₁" => ((F.portion (And.right (Views.lengths z v₀))))
local notation "𝔽₂" => (Bin.indices (Trio.full 𝔽₀))
local notation "𝔽₃" => (Bin.indices (Trio.full 𝔽₁))

open Sweep.Beacon Table.Recorder
variable {ν₀ : Stamp (side n) (Sweep.width X I)} {j' j'' : Coord m}
local notation "𝕡₄" => (stripTimes m k (Fin.val 𝕋₇) (Fin.val 𝕋₉))
local notation "𝕡₅" => (stripTimes m k F.offset (F.offset+p*F.period-1))
local notation "𝕡₇" => (F.offset/k)
local notation "𝕡₈" => (Dates X I 𝔽₂ 𝔽₃ 𝕡₁ 𝕡₂ 𝕡₃ 𝕡₄ k)

include z

theorem pin_band (v : Fin (side n)) :
    (bandOf m k (𝕡₀ v)).val = v.val/k := by
  rw [band_val z.mesh z.pos,pinSlot,stage_clock]

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Views.bands :
    (𝕋₇).val/k = 𝕡₇ + 𝔻₃ ∧
    (𝕋₈).val/k = 𝕡₇ + (𝔻₃+a) ∧
    (𝕋₉).val/k = 𝕡₇ + (𝔻₃+(a+a)) := by
  rw [v₀.start.position,v₀.middle.position,v₀.finish.position,
    Nat.add_mul_div_right _ _ z.pos,Nat.add_mul_div_right _ _ z.pos,
    Nat.add_mul_div_right _ _ z.pos]
  exact ⟨rfl,rfl,rfl⟩

theorem Views.dates (ha : 0 < a) : 𝕡₈ := by
  obtain ⟨h₁,h₂,h₃⟩ := v₀.bands z
  have hm (v : Fin (side n)) (hl : (𝕋₇).val/k ≤ v.val/k)
      (hr : v.val/k ≤ (𝕋₉).val/k) : bandOf m k (𝕡₀ v) ∈ 𝕡₄ :=
    mem_filter.mpr ⟨mem_univ _,by rw [pin_band z]; exact ⟨hl,hr⟩⟩
  refine ⟨hm _ le_rfl (by omega),hm _ (by omega) (by omega),hm _ (by omega) le_rfl,
    ?_,?_,?_,?_⟩
  · intro he
    have := congrArg ZMod.val he
    rw [pin_band z,pin_band z] at this
    omega
  · intro he
    have := congrArg ZMod.val he
    rw [pin_band z,pin_band z] at this
    omega
  · intro he
    have := congrArg ZMod.val he
    rw [pin_band z,pin_band z] at this
    omega
  intro v hv
  obtain ⟨e₁,e₂⟩ := v₀.cover (X := X) (I := I) z
  have hh : 𝕡₁ ≤ 𝕡₀ v ∧ 𝕡₀ v ≤ 𝕡₃ := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨hl,hr⟩ := (e₁.exacts _).mp h
      exact ⟨hl,hr.le.trans e₂.ordered⟩
    obtain ⟨hl,hr⟩ := (e₂.exacts _).mp h
    exact ⟨e₁.ordered.trans hl,hr.le⟩
  exact hm v (Nat.div_le_div_right ((pins_strict X I).le_iff_le.mp hh.1))
    (Nat.div_le_div_right ((pins_strict X I).le_iff_le.mp hh.2))

theorem Aligned.full_labels (hu : Wire.zIndex n u ∈ 𝓢₇) :
    bandOf m k (𝕡₀ u) ∈ 𝕡₅ := by
  obtain ⟨hl,hr⟩ := F.in_range hu
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [pin_band z]
    exact ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hr⟩⟩

end AH.Census.Group.Trio
