module

public import Pairing.Reservoir
public import Pairing.Shapes
public import Pairing.SharpUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Electronic density, mismatch and stiffness upper bounds in the two geometries -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH
open Jastrow Spectral

variable {t U ν β K : ℝ} (h : Region t U ν β)
include h

theorem cubic_density (l : ℕ) (hw : Real.sqrt (1/ν) ≤ side l) :
    ν/1600000 ≤ density (cubic l) t U (chem 3 t U ν) β ∧
    density (cubic l) t U (chem 3 t U ν) β ≤ 525000 * ν ∧
    density (cubic l) t U (chem 3 t U ν) β < 1/2 := by
  refine ⟨?_,cubic_density_upper _ h.window hw h.two,h.window.cubic_nonhalf _⟩
  simpa only [Fintype.card_fin,mul_one] using
    density_lower (simple_cubic l) (.inr (Fintype.card_fin 3)) h le_rfl
      (flat_shape _ h.one) (cube l) hw

theorem planar_density (l : ℕ) (hw : Real.sqrt (1/ν) ≤ side l)
    (hk : 4 ≤ K) (hs : (K+1)^2 * ν ≤ 1) :
    target K ν / 1600000 ≤ density (square l) t U (chem 2 t U ν) β ∧
    density (square l) t U (chem 2 t U ν) β ≤ 525000 * target K ν ∧
    density (square l) t U (chem 2 t U ν) β < 1/2 := by
  refine ⟨?_,planar_density_upper _ h.window hw h.two hk,h.window.planar_nonhalf _⟩
  obtain ⟨q,hq⟩ := hole_shape l h.hν h.one hk hs
  simpa only [Fintype.card_bool,target] using
    density_lower (simple_square l) (.inl Fintype.card_bool) h
      (one_le_logCell hk h.hν h.one) hq (plane l) hw

theorem cubic_response_upper (l : ℕ) (hw : Real.sqrt (1/ν) ≤ side l) (i : Fin 3) :
    stiffness (cubic l) t U (chem 3 t U ν) β i (side l) ≤ 160000000 * scale t U * ν := by
  have hc := h.window.cold (.inr (Fintype.card_fin 3))
  have e := stiff_upper (cubic l) (simple_cubic l).nz hc i (NeZero.pos (side l))
  rw [Fintype.card_fin] at e
  have hp := mul_pos hc.Jpos h.hν
  apply e.trans
  norm_num [hopConst]
  linarith only [hp,mul_le_mul_of_nonneg_left (cubic_density h l hw).2.1 hc.Jpos.le]

theorem planar_response_upper (l : ℕ) (hw : Real.sqrt (1/ν) ≤ side l) (hk : 4 ≤ K)
    (i : Bool) : stiffness (square l) t U (chem 2 t U ν) β i (side l) ≤
      110000000 * scale t U * target K ν := by
  have hc := h.window.cold (.inl Fintype.card_bool)
  have e := stiff_upper (square l) (simple_square l).nz hc i (NeZero.pos (side l))
  rw [Fintype.card_bool] at e
  have hp : 0 < scale t U * target K ν :=
    mul_pos hc.Jpos (mul_pos h.hν (zero_lt_one.trans_le (one_le_logCell hk h.hν h.one)))
  apply e.trans
  norm_num [hopConst]
  linarith only [hp,mul_le_mul_of_nonneg_left (planar_density_upper l h.window hw h.two hk)
    hc.Jpos.le]

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {L : ℕ} [NeZero L]
local notation "m" => chem (Fintype.card I) t U ν

theorem relative_budget (g : Grid δ L) (hs : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
    (hw : Real.sqrt (1/ν) ≤ L) (hn : ν / 1600000 ≤ density δ t U m β) :
    perSite δ t U m β ≤ 1700000000 * ν * density δ t U m β := by
  linarith only [sharp_budget g hs hd h.window hw h.two,
    mul_le_mul_of_nonneg_left hn h.hν.le,sq_nonneg ν]

end AH
