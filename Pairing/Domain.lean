module

public import Pairing.Dilution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# An explicit non-half-filled window

Here w = 4 suffices for the strict inequality. The variable-box theorem
is available separately for sending the density to zero.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH
open Spectral

structure Window (t U ν β : ℝ) : Prop where
  ht : 0 < t
  hU : 0 < U
  hν : 0 < ν
  tiny : ν ≤ 1 / 1000000
  small : t/U ≤ ν / 400000
  low : 1 ≤ ν * (β * scale t U)

variable {t U ν β : ℝ} (w : Window t U ν β)

namespace Window
include w

theorem cold {d : ℕ} (h : d = 2 ∨ d = 3) : Cold d t U ν β := by
  have hv : 0 < ν := w.hν
  have he : (d:ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
  have h₂ : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hs := (div_le_iff₀ w.hU).mp w.small
  have hu := w.hU
  refine ⟨w.ht,hu,hv.le,?_,?_,?_⟩
  · linarith only [h₂,w.tiny]
  · linarith only [hs,hu,mul_le_mul_of_nonneg_right w.tiny hu.le,
      mul_le_mul_of_nonneg_right he w.ht.le]
  · apply le_of_mul_le_mul_left _ hv
    linarith only [w.low,w.tiny]

theorem small_loss {d : ℕ} (h : d = 2 ∨ d = 3) : loss d t U ≤ ν := by
  have hs := w.small
  have hv := w.hν
  rcases h with rfl|rfl <;> norm_num [loss,hopConst] <;> linarith

theorem planar_nonhalf (n : ℕ) :
    density (square n) t U (chem 2 t U ν) β < 1/2 := by
  have hc : Fintype.card Bool = 2 := Fintype.card_bool
  have he : resistance Bool (2*4) ≤ 32 := by
    apply (cap_two _ _ hc).trans
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have hd := dilute (plane n) (simple_square n) (w.cold (.inl hc)) (w.small_loss (.inl hc))
    w.low (show 4 ≤ side n by unfold side; omega) he
  rw [hc] at hd
  norm_num at hd
  linarith only [hd,w.tiny]

theorem cubic_nonhalf (n : ℕ) :
    density (cubic n) t U (chem 3 t U ν) β < 1/2 := by
  have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin _
  have hd := dilute (cube n) (simple_cubic n) (w.cold (.inr hc)) (w.small_loss (.inr hc))
    w.low (show 4 ≤ side n by unfold side; omega) (cap_three _ _ hc)
  rw [hc] at hd
  norm_num at hd
  linarith only [hd,w.tiny]

end Window
end AH
