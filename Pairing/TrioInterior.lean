module

public import Pairing.TrioLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A protected band cannot acquire extra neighbours across the periodic seam -/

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

open Sweep.Beacon Table.Recorder
variable {ν₀ : Stamp (side n) (Sweep.width X I)} {j' j'' : Coord m}
local notation "𝕡₄" => (stripTimes m k (Fin.val 𝕋₇) (Fin.val 𝕋₉))
local notation "𝕡₇" => (F.offset/k)

theorem inner_rad (hl : r ≤ j'.val) (hr : j'.val+r ≤ side m)
    (hd : rad (j''-j') < r) : j'.val < j''.val+r ∧ j''.val < j'.val+r := by
  have h (u v : Coord m) (he : v.val ≤ u.val) (hg : rad (u-v) < r) :
      u.val-v.val < r ∨ side m-(u.val-v.val) < r := by
    have hx := ZMod.val_lt u
    have hv : (((u.val-v.val:ℕ):Coord m)) = u-v := by
      rw [Nat.cast_sub he,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [← hv,rad,ZMod.val_natCast_of_lt (by omega)] at hg
    exact min_lt_iff.mp hg
  rcases le_total j'.val j''.val with hh|hh
  · have := h j'' j' hh hd
    have := ZMod.val_lt j''
    omega
  rw [Beacon.turn] at hd
  have := h j' j'' hh hd
  omega

include z

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Aligned.cut_margin (hf : 𝓐₁) :
    (𝓛₁).val/k ≤ 𝕡₇+3 ∧
    𝕡₇+ℓ₀ ≤ (𝓡₁).val/k+3 ∧ 𝕡₇+ℓ₀ ≤ side m := by
  have hl := z.left hf
  have hr := z.right hf
  have he := z.short_edge
  have hh : F.offset+p*F.period ≤ side n := F.stop
  rw [z.width] at hr hh
  have h₁ : (𝓛₁).val ≤ F.offset+3*k := by omega
  have h₂ : F.offset+ℓ₀*k ≤ (𝓡₁).val+3*k := by omega
  have ha : (𝓛₁).val/k ≤ (F.offset+3*k)/k := Nat.div_le_div_right h₁
  have hb : (F.offset+ℓ₀*k)/k ≤ ((𝓡₁).val+3*k)/k := Nat.div_le_div_right h₂
  have hc : (F.offset+ℓ₀*k)/k ≤ side n/k := Nat.div_le_div_right hh
  rw [z.mesh,Nat.mul_div_cancel _ z.pos] at hc
  simp only [Nat.add_mul_div_right _ _ z.pos] at ha hb hc
  exact ⟨ha,hb,hc⟩

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Views.nearby (hf : 𝓐₁) (hr : r+3 ≤ 𝔻₃) (hj : j' ∈ 𝕡₄)
    (hd : rad (j''-j') < r) : (𝓛₁).val/k < j''.val ∧ j''.val < (𝓡₁).val/k := by
  obtain ⟨h₁,_,h₂⟩ := v₀.bands z
  obtain ⟨ha,hb,hc⟩ := z.cut_margin hf
  have hl : (𝕋₇).val/k ≤ j'.val := (mem_filter.mp hj).2.1
  have hu : j'.val ≤ (𝕋₉).val/k := (mem_filter.mp hj).2.2
  rw [h₁] at hl
  rw [h₂] at hu
  have hl' := (Nat.add_le_add_left hr (F.offset/k)).trans hl
  have hm := flank_eq v₀.room
  have := inner_rad (j' := j') (r := r) ((Nat.le_add_right r 3).trans ((Nat.le_add_left ..).trans hl')) (by omega) hd
  omega

end AH.Census.Group.Trio
