module

public import Pairing.RingRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The mesh can be grouped into equal periodic time bands -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

def band (n k : ℕ) (z : Coord m) := univ.filter fun i : Fin (side n) =>
  z.val*k ≤ i.val ∧ i.val < z.val*k+k

def period (k : ℕ) (z : Coord m) (t : Coord n) :=
  (rad (t - stretch n k z):ℝ)/k

variable (h : side n = side m*k) (hk : 0 < k)

theorem band_card (z : Coord m) : (band n k z).card ≤ k := by
  refine le_trans (card_le_card_of_injOn (fun i : Fin (side n) => i.val-z.val*k)
    (t := range k) ?_ ?_) (card_range k).le
  · intro i hi
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    exact mem_range.mpr (by change i.val - z.val*k < k; omega)
  intro i hi j hj he
  have h₁ := (mem_filter.mp hi).2.1
  have h₂ := (mem_filter.mp hj).2.1
  exact Fin.ext (by change i.val - z.val*k = j.val - z.val*k at he; omega)

include h hk

theorem band_size (z : Coord m) : (band n k z).card * (dt (side n)*(side m:ℝ)) ≤ 1 := by
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (band_card (n := n) (k := k) z))
    (by unfold dt; positivity))
  rw [dt,h,Nat.cast_mul]
  exact le_of_eq (by field_simp)

omit h hk in
theorem near_time {z : Coord m} {u : Fin (side n)} (hu : u ∈ band n k z) :
    rad (zIndex n u - stretch n k z) ≤ k := by
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hu
  have hv : zIndex n u - stretch n k z = ↑(u.val-z.val*k) := by
    rw [Nat.cast_sub hl]
    rfl
  rw [hv,rad,ZMod.val_natCast_of_lt (by omega : u.val-z.val*k < side n)]
  omega

omit h in
theorem inner_time {z : Coord m} {u : Fin (side n)} (hu : u ∈ band n k z) :
    period k z (zIndex n u) ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (k:ℝ))).mpr
  exact Nat.cast_le.mpr (near_time hu)

theorem outer_time {w : Coord m} {u : Fin (side n)} (hu : u ∈ band n k w) (z : Coord m) :
    (rad (z-w):ℝ) ≤ period k z (zIndex n u) + 1 := by
  have hl := through (stretch n k z) (zIndex n u) (stretch n k w)
  rw [stretch_distance h hk,turn (stretch n k z) (zIndex n u)] at hl
  have ht : (rad (z-w):ℝ)*k ≤ rad (zIndex n u-stretch n k z) + (k:ℝ) := by
    exact_mod_cast hl.trans (Nat.add_le_add_left (near_time hu) _)
  unfold period
  field_simp
  linarith

omit h in
theorem period_step (t : Coord n) (z : Coord m) :
    |period k z (t+1) - period k z t| ≤ 1/k := by
  have he := Planar.rad_step (t - stretch n k z)
  rw [show t - stretch n k z + 1 = t+1-stretch n k z by abel] at he
  rw [period,period,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (k:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  have h₁ : (rad (t+1-stretch n k z):ℝ) ≤ rad (t-stretch n k z) + 1 := by exact_mod_cast he.1
  have h₂ : (rad (t-stretch n k z):ℝ) ≤ rad (t+1-stretch n k z) + 1 := by exact_mod_cast he.2
  constructor <;> linarith

end AH.Sweep.Beacon
