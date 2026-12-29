module

public import Pairing.FluxSum
public import Pairing.Seams
public import Pairing.Domain
public import Pairing.Comparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The opposite-spin helicity modulus is exponentially small in the period -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH
open Spectral Wire

variable {n : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ ν β : ℝ}

theorem seam_exp (n : ℕ) : Real.exp (-2*sepCost n) = 64 * (1/2:ℝ)^(side n) := by
  rw [sepCost,show -2 * (((side n:ℝ)/2 - 3) * Real.log 2) =
    (6:ℕ) * Real.log 2 + (side n:ℝ) * (-Real.log 2) by push_cast; ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem spin_response (g : Grid δ (side n)) (hδ : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hc : 1024 * Fintype.card I * t ≤ U) (i : I) :
    |response δ t U μ β i true (side n)| ≤
      65536 * scale t U * Fintype.card X * (1/2:ℝ)^(side n) := by
  have hu := seam_axial g i 0
  have hv := seam_axial g i (antipode n)
  have he := flux_sum hδ ht hU hμ hβ hc (lat_smooth g i) i
    (seam_nn g i (antipode n)) (seam_nn g i 0) (fun _ _ => separate g i)
  rw [axial_total hu,axial_total hv,seam_exp] at he
  rw [response_seams t U μ β hu hv (Wire.disjoint g i) (NeZero.pos _) hβ,abs_div,
    abs_of_pos (mul_pos (Z_pos δ t U μ β) (by positivity)),abs_mul,abs_of_pos hβ]
  apply (div_le_div_of_nonneg_right he (mul_pos (Z_pos δ t U μ β) (by positivity)).le).trans_eq
  have hz := Z_pos δ t U μ β
  have hn : 0 < (Fintype.card X : ℝ) := by positivity
  unfold scale
  field_simp
  ring

theorem Window.wire (w : Window t U ν β) {d : ℕ} (hd : d = 2 ∨ d = 3) :
    1024 * (d:ℝ) * t ≤ U := by
  have he : (d:ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
  linarith only [(div_le_iff₀ w.hU).mp w.small,w.hU,mul_le_mul_of_nonneg_right w.tiny w.hU.le,
    mul_le_mul_of_nonneg_right he w.ht.le]

theorem spin_and_pair (g : Grid δ (side n)) (hδ : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (w : Window t U ν β) (i : I) :
    let μ := chem (Fintype.card I) t U ν
    let ε := 65536 * scale t U * (side n:ℝ)^(Fintype.card I) * (1/2:ℝ)^(side n)
    |response δ t U μ β i true (side n)| ≤ ε ∧ -ε ≤ stiffness δ t U μ β i (side n) := by
  have hh := w.cold hd
  have he := spin_response g hδ w.ht w.hU hh.μle hh.hβ (w.wire hd) i
  have hm : Fintype.card X = (side n)^(Fintype.card I) :=
    (Fintype.card_congr g.lay.toEquiv).symm.trans (torus_card I _)
  rw [hm,Nat.cast_pow] at he
  exact ⟨he,(abs_le.mp he).1.trans (spin_le_pair δ t U _ β i w.hU.le hh.hβ (NeZero.pos _))⟩

end AH
