module

public import Pairing.UnionScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform coarse time scales for electronic sweeps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

open Census.Group
variable {t U β : ℝ}
local notation "Y" => dilate t U
local notation "M" => (side m:ℝ)

theorem coarse_exists {τ : ℝ} (h : 4 ≤ τ) :
    ∃ p : ℕ, 1 ≤ τ/(side p:ℝ) ∧ τ/(side p:ℝ) ≤ 2 := by
  have hp : 4 ≤ ⌊τ⌋₊ := Nat.le_floor (by norm_num; exact h)
  let p := ⌊τ⌋₊-4
  have hh : side p = ⌊τ⌋₊ := Nat.sub_add_cancel hp
  have hz : 0 < (side p:ℝ) := by unfold side; positivity
  refine ⟨p,(one_le_div hz).mpr (by rw [hh]; exact Nat.floor_le (by linarith)),?_⟩
  apply (div_le_iff₀ hz).mpr
  rw [hh]
  linarith only [Nat.lt_floor_add_one τ,show (4:ℝ) ≤ ⌊τ⌋₊ by exact_mod_cast hp]

variable (ht : 0 < t) (hU : 0 < U) (hy : 1024 ≤ dilate t U)
include ht hU hy

theorem many_steps {d : ℕ} (hd : d ≤ 3) : 512*d*t*Y^16 ≤ U := by
  have dh : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have hy' : 1 ≤ Y := by linarith
  have h : 512*(d:ℝ) ≤ Y^84 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hy 2
    exact le_trans (by linarith : 512*(d:ℝ) ≤ Y^2) (pow_le_pow_right₀ hy' (by decide))
  rw [mul_right_comm,← le_div_iff₀ ht,← dilate_spec ht hU]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Y^16)).trans_eq (by rw [← pow_add])

variable (hc : 1 ≤ β*scale t U/(side m:ℝ))
include hc

theorem time_margin : 128 * M * Y ≤ β*U := by
  have hp : 0 < M := by unfold side; positivity
  have hy' : 1 ≤ Y := by linarith
  have h : 256*Y ≤ Y^200 := by
    rw [show (200:ℕ) = 199+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right ((by rw [pow_one]; linarith : 256 ≤ Y^1).trans
      (pow_le_pow_right₀ hy' (by decide))) (by positivity)
  rw [show (200:ℕ)=100*2 by decide,pow_mul,dilate_spec ht hU] at h
  have hh := mul_le_mul ((one_le_div hp).mp hc) h (by positivity)
    (show 0 ≤ β*scale t U from hp.le.trans ((one_le_div hp).mp hc))
  have he : β*scale t U*(U/t)^2 = 2*(β*U) := by rw [scale]; field_simp
  rw [he] at hh
  linarith only [hh]

theorem time_log : 128 * M * Real.log Y ≤ β*U := by
  exact le_trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < Y)).trans (sub_le_self _ zero_le_one))
    (by positivity)) (time_margin ht hU hy hc)

theorem band_room (he : side n = side m*k) (hk : 0 < k) {h : ℕ}
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h) : 8*L+1 ≤ k := by
  have hp : 0 < M := by unfold side; positivity
  have hw := time_margin ht hU hy hc
  have hh := hg.hi
  rw [dt,he,Nat.cast_mul] at hh
  field_simp at hh
  have hz : (0:ℝ) < M*Y := by positivity
  have : (8:ℝ)*L+1 ≤ k := by
    apply le_of_mul_le_mul_right _ hz
    have hs : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hs' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := hg.fits; omega)
    linarith only [mul_le_mul_of_nonneg_right hs' hz.le,hh,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_right hs hz.le]
  exact_mod_cast this

end AH.Sweep.Beacon
