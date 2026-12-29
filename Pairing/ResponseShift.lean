module

public import Pairing.SpinField
public import Pairing.SpinDecay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The full static response is unchanged by moving either seam -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
namespace AH.Wire
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] {δ : I → X} (t : ℝ) {i : I}
  {v q p : X → ℝ}

theorem axial_total (h : axial δ i v (1-q)) : ∑ x, q x = Fintype.card X := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl fun x _ => h.1 x
  have ht : (∑ x, v (x + δ i)) = ∑ x, v x := Equiv.sum_comp (Equiv.addRight (δ i)) v
  simp only [Pi.sub_apply, Pi.one_apply,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,ht,sub_self] at he
  exact (sub_eq_zero.mp he.symm).symm

variable [Fintype I] (U μ β : ℝ)

def mixedSpin (δ : I → X) (t U μ β : ℝ) (i : I) (q p : X → ℝ) : ℝ :=
  (heat δ t U μ β * diaOp δ t i (q*p)).trace +
    β * sus ((-β) • H δ t U μ) (fluxOp δ t i q) (fluxOp δ t i p)

theorem mixed_swap :
    mixedSpin δ t U μ β i p q = mixedSpin δ t U μ β i q p := by
  rw [mixedSpin,mixedSpin,mul_comm p,sus_swap]

theorem mixed_sub (q p w : X → ℝ) : mixedSpin δ t U μ β i (q-p) w =
    mixedSpin δ t U μ β i q w - mixedSpin δ t U μ β i p w := by
  rw [mixedSpin,mixedSpin,mixedSpin,sub_mul,dia_sub,flux_sub,Matrix.mul_sub,trace_sub,sus_sub']
  ring

theorem mixed_vanish (h : axial δ i v q) (p : X → ℝ) : mixedSpin δ t U μ β i q p = 0 := by
  have he := sus_derivative ((-β) • H δ t U μ) (twistCharge v) (fluxOp δ t i p)
  have hg : ad ((-β) • H δ t U μ) (twistCharge v) = β • fluxOp δ t i q := by
    rw [ad_smul,← twist_H t h U μ,ad,ad,neg_smul,← smul_neg,neg_sub]
  rw [hg,sus_smul',twist_current t h,Matrix.mul_neg,trace_neg] at he
  rw [mixedSpin,he,heat,add_neg_cancel]

theorem move_seams {u : X → ℝ} (hg : axial δ i v (1-q)) (hh : axial δ i u (1-p))
    (hp : q*p = 0) :
    mixedSpin δ t U μ β i 1 1 =
      β * sus ((-β) • H δ t U μ) (fluxOp δ t i q) (fluxOp δ t i p) := by
  have he := mixed_vanish t U μ β hg 1
  have he' := mixed_vanish t U μ β hh q
  rw [mixed_sub] at he he'
  rw [sub_eq_zero.mp he,mixed_swap,sub_eq_zero.mp he',mixed_swap,mixedSpin,hp]
  simp [diaOp]

theorem response_seams {u : X → ℝ} (hg : axial δ i v (1-q)) (hh : axial δ i u (1-p))
    (hp : q*p = 0) {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    response δ t U μ β i true L =
      (β * sus ((-β) • H δ t U μ) (fluxOp δ t i q) (fluxOp δ t i p)) /
        (Z δ t U μ β * (4 * Fintype.card X)) := by
  rw [← move_seams t U μ β hg hh hp,response_eq δ t U μ β i true hL hβ,mixedSpin,one_mul,
    dia_one,flux_one,sus,form,avg,← add_div]
  ring

end AH.Wire
