module

public import Pairing.Capacity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Optimising the pinning length separately at each local occupation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block
open Spectral

def cap (L : ℕ) := 4 * (1 + Real.log (2*(L:ℝ)))

variable {L w : ℕ}

theorem cap_pos (L : ℕ) [NeZero L] : 0 < cap L := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast NeZero.pos L
  have he := Real.log_nonneg (show (1:ℝ) ≤ 2*L by linarith)
  unfold cap; positivity

theorem cap_mono {I : Type} [Fintype I] (hi : Fintype.card I = 2)
    [NeZero w] (hw : w ≤ L) : resistance I (2*w) ≤ cap L := by
  have h : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  apply (cap_two _ _ hi).trans
  unfold cap
  push_cast
  gcongr

theorem width_for_sector {k : ℕ} (hk : 2 ≤ k) (hc : k ≤ L^2) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ L ∧
      (L:ℝ)^2 / (w:ℝ)^2 ≤ (k:ℝ)/2 ∧ (k:ℝ)*(w:ℝ)^2 ≤ 8*(L:ℝ)^2 := by
  have he : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hL : (k:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hc
  have hp : 0 < (k:ℝ) := by linarith
  let a : ℝ := 2*(L:ℝ)^2 / k
  have h1 : 1 ≤ a := by unfold a; rw [le_div_iff₀ hp]; linarith
  have h2 : a ≤ (L:ℝ)^2 := by
    unfold a; rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (L:ℝ))]
  let w := ⌈Real.sqrt a⌉₊
  have hw : Real.sqrt a ≤ w := Nat.le_ceil _
  have h3 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr h1
  have hw1 := h3.trans hw
  have h4 : (w:ℝ) ≤ 2*Real.sqrt a := by
    unfold w
    linarith only [h3,Nat.ceil_lt_add_one (Real.sqrt_nonneg a)]
  refine ⟨w,by exact_mod_cast hw1,Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity,h2⟩),?_,?_⟩
  · have hw0 := zero_lt_one.trans_le hw1
    have h5 := (Real.sqrt_le_iff.mp hw).2
    unfold a at h5
    rw [div_le_iff₀ hp] at h5
    field_simp
    linarith only [h5]
  have h6 := pow_le_pow_left₀ (by positivity : 0 ≤ (w:ℝ)) h4 2
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans h1)] at h6
  unfold a at h6
  field_simp at h6
  linarith only [h6]

end AH.Block
