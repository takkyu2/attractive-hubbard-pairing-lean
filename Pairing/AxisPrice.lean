module

public import Pairing.AxisFoliation
public import Pairing.EditionResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit positive current budget per physical volume -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Spectral Census.Group Records Sweep Sweep.Beacon Wire QXY.Dipole Filter Topology

namespace Torque

def gain (b β : ℝ) := 1/(256*b*β)
def lower (b β : ℝ) := 1/(512*b*β)
def error (l : ℕ) := 2*((1/32)/(side l:ℝ))

variable {l w n : ℕ} {b β t U : ℝ}

theorem pos (hb : 0 < b) (hβ : 0 < β) : 0 < lower b β := by
  unfold lower
  positivity

theorem unit_reward : 1 ≤ reward 8 := by
  have he := Real.add_one_le_exp (-softness*(2*8+8))
  unfold reward
  unfold softness at he ⊢
  linarith only [he,rare_small]

theorem residual (l : ℕ) : 1/128 ≤ reward 8 / 64 - 2*(error l)^2 := by
  have hl : 1 ≤ (side l:ℝ) := by unfold side; push_cast; linarith
  have hz : 0 ≤ error l := by unfold error; positivity
  have he : error l ≤ 2*(1/32) := mul_le_mul_of_nonneg_left
    (div_le_self (by norm_num) hl) zero_le_two
  linarith only [unit_reward,pow_le_pow_left₀ hz he 2]

theorem fits (l : ℕ) : 2*(error l)^2 ≤ reward 8 / 64 := by
  linarith only [residual l]

theorem cost {L V M : ℕ} (hb : 0 < b) (hβ : 0 < β)
    (hv : (V:ℝ) ≤ M * b * (side L:ℝ)^2) :
    gain b β * V * β ≤
      1/2 * ((M:ℝ) * (reward 8/64 - 2*(error L)^2)) * (side L:ℝ)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (residual L) (Nat.cast_nonneg M)) (by norm_num : (0:ℝ) ≤ 1/2)) (sq_nonneg _))
  unfold gain
  field_simp
  linarith only [hv]

theorem grid_size {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
    (G : Grid δ (side l)) : Fintype.card X = side l ^ Fintype.card I :=
  (Fintype.card_congr G.lay.toEquiv).symm.trans (torus_card I _)

theorem size_three (h : Mesh (side l) n (4*w)) :
    (Fintype.card (AH.Cube l):ℝ) ≤
      (Fintype.card (QXY.Coord n):ℝ) * (8*(w:ℝ)) * (side l:ℝ)^2 := by
  have he : side l ≤ QXY.side n * (8*w) := by
    have hu := h.more
    rw [Nat.succ_mul] at hu
    have hw : 4*w ≤ QXY.side n * (4*w) := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    rw [show 8*w = 4*w+4*w by omega,Nat.mul_add]
    omega
  have ha : (side l:ℝ) ≤ QXY.side n * (8*(w:ℝ)) := by exact_mod_cast he
  rw [grid_size (Spectral.cube l),Fintype.card_fin,
    show Fintype.card (QXY.Coord n) = QXY.side n from ZMod.card _,Nat.cast_pow,show (side l:ℝ)^3 = (side l:ℝ)*(side l:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

theorem size_two (l : ℕ) :
    (Fintype.card (AH.Plane l):ℝ) ≤ (Fintype.card Unit:ℝ) * 1 * (side l:ℝ)^2 := by
  rw [grid_size (Spectral.plane l),Fintype.card_bool]
  simp

theorem small_spin (hb : 0 < b) (hβ : 0 < β) (t U : ℝ) (d : ℕ) :
    ∀ᶠ l in atTop, lower b β ≤ gain b β -
      65536 * AH.scale t U * (side l:ℝ)^d * (1/2:ℝ)^(side l) := by
  have hl : Tendsto side atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j 4) tendsto_id
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).comp hl).const_mul (65536 * AH.scale t U)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (pos hb hβ))] with l hs
  have hc : gain b β = 2*lower b β := by unfold gain lower; field_simp; ring
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,mul_div_assoc,hc]
  change 65536 * AH.scale t U * ((side l:ℝ)^d / 2^(side l)) < lower b β at hs
  linarith only [hs]

end Torque

end AH.Mosaic.Atlas
