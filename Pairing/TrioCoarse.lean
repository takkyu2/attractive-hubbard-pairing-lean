module

public import Pairing.TrioPhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical band length and coarse clock at every sufficiently low temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ϱ₀" => (τ/(side m:ℝ))
local notation "ℓ₀" => (runLength A)

def spanUnits (σ : ℝ) : ℕ := ⌈2*σ^2⌉₊

theorem span_units (hs : 1 ≤ σ) :
    0 < spanUnits σ ∧ 2*σ^2 ≤ (spanUnits σ:ℝ) ∧ (spanUnits σ:ℝ) ≤ 3*σ^2 := by
  have hh : 1 ≤ σ^2 := one_le_pow₀ hs
  exact ⟨Nat.ceil_pos.mpr (by linarith only [hh]),Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*σ^2)).le.trans (by linarith only [hh])⟩

theorem half_time (hs : 1 ≤ σ) (hl : 1 ≤ ϱ₀) (hh : ϱ₀ ≤ 4/3) :
    2*σ^2 ≤ (spanUnits σ:ℝ)*ϱ₀ ∧ (spanUnits σ:ℝ)*ϱ₀ ≤ 4*σ^2 := by
  have he := (span_units hs).2
  exact ⟨he.1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl),
    (mul_le_mul he.2 hh (by linarith only [hl]) (by positivity)).trans_eq (by ring)⟩

theorem time_budget {w : ℕ} (hs : 1 ≤ σ) (hw : 4*σ ≤ (w:ℝ)) :
    schedule (spanUnits σ) ≤ 8*(w:ℝ)^2 := by
  have hb := (span_units hs).2.2
  have hh := pow_le_pow_left₀ (by positivity) hw 2
  unfold schedule runLength
  push_cast
  linarith only [hb,hh,one_le_pow₀ hs (n := 2)]

def blockUnits (w : ℕ) (σ : ℝ) := w*w/2 + spanUnits σ

theorem block_units (w : ℕ) (hs : 1 ≤ σ) :
    0 < blockUnits w σ ∧ w*w + spanUnits σ ≤ 2*blockUnits w σ := by
  have := (span_units hs).1
  unfold blockUnits
  omega

theorem block_budget {w : ℕ} (hs : 1 ≤ σ) (hw : 8*σ ≤ (w:ℝ)) :
    schedule (blockUnits w σ) ≤ 8*(w:ℝ)^2 := by
  have hb := (span_units hs).2.2
  have hh := pow_le_pow_left₀ (by positivity) hw 2
  have hx : 2*((w*w/2:ℕ):ℝ) ≤ (w:ℝ)*w := by
    exact_mod_cast (show 2*(w*w/2) ≤ w*w by omega)
  unfold schedule runLength blockUnits
  push_cast
  linarith only [hb,hh,hx,one_le_pow₀ hs (n := 2)]

theorem coarse (h : ((8*A+4:ℕ):ℝ) ≤ τ) :
    ∃ m : ℕ, 8*A+4 ≤ side m ∧ 1 ≤ τ/(side m:ℝ) ∧ τ/(side m:ℝ) ≤ 4/3 := by
  have hp := Nat.le_floor h
  let m := ⌊τ⌋₊-4
  have hh : side m = ⌊τ⌋₊ := Nat.sub_add_cancel (by omega)
  have hz : 0 < (side m:ℝ) := by positivity
  refine ⟨m,hh.symm ▸ hp,(one_le_div hz).mpr (by rw [hh]; exact Nat.floor_le ((Nat.cast_nonneg _).trans h)),?_⟩
  apply (div_le_iff₀ hz).mpr
  rw [hh]
  have he : 4 ≤ (⌊τ⌋₊:ℝ) := by exact_mod_cast (by omega : 4 ≤ ⌊τ⌋₊)
  linarith only [he,Nat.lt_floor_add_one τ]

theorem eventual_sizes (hA : 0 < A) (N : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∃ q W, Sizes A K q W ∧ N ≤ q := by
  have he : Tendsto (fun K : ℕ => (2:ℕ)^K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [he.eventually (eventually_ge_atTop ((N+3)*(3*ℓ₀)))] with K hK
  have hl := Nat.mul_le_mul_right (3*ℓ₀) (by omega : 3 ≤ N+3)
  obtain ⟨q,W,hq,rfl⟩ := choose_sizes hA (hl.trans hK)
  refine ⟨_,_,hq,(show N ≤ N+3 by omega).trans ?_⟩
  exact (Nat.le_div_iff_mul_le (by unfold runLength; omega)).mpr hK

end AH.Census.Group.Trio
