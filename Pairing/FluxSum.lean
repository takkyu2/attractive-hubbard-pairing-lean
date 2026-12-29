module

public import Pairing.ResponseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing local susceptibilities with the exact mass of each seam -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Wire

variable {X I : Type} [Fintype X] {t U β D μ : ℝ} {K C : Op X}

theorem sub_est {a b r : ℝ} (hβ : 0 < β) (ha : β * |a| ≤ r) (hb : β * |b| ≤ r) :
    β * |a-b| ≤ 2*r := by
  exact (mul_le_mul_of_nonneg_left (abs_sub a b) hβ.le).trans (by rw [mul_add,two_mul]; exact add_le_add ha hb)

variable [AddCommGroup X] {δ : I → X} {i : I} {p q : X → ℝ}

theorem mass_bound {r : ℝ} (ht : 0 < t) (hβ : 0 < β) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x, p x ≠ 0 → β * |sus K C (fluxBond x (x+δ i))| ≤ r) :
    β * |sus K C (fluxOp δ t i p)| ≤ t * (∑ x, p x) * r := by
  rw [fluxOp,sus_smul,abs_mul,abs_of_pos ht,sus_sum,mul_left_comm,mul_assoc t]
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hβ.le).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sus_smul,abs_mul,abs_of_nonneg (hp _),mul_left_comm]
  by_cases he : p x = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x he) (hp _)

variable [Fintype I] {v : X → ℝ} (hδ : Simple δ)
  (ht : 0 < t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
  (hc : 1024 * Fintype.card I * t ≤ U)
  (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2)
include hδ ht hU hμ hβ hc hv

theorem flux_pair {x y z w : X} (hxy : x ≠ y) (hzw : z ≠ w)
    (hD : ∀ a, a = x ∨ a = y → ∀ b, b = z ∨ b = w → v b - v a ≤ -D) :
    β * |sus ((-β) • H δ t U μ) (fluxBond z w) (fluxBond x y)| ≤
      2*(2*(2048 * Z δ t U μ β * Real.exp (-2*D) / U)) := by
  rw [fluxBond,fluxBond,sus_sub',sus_sub,sus_sub]
  apply sub_est hβ <;> apply sub_est hβ
  · exact spin_sus hδ ht hU hμ hβ hc hv hxy hzw hD
  · exact spin_sus hδ ht hU hμ hβ hc hv hxy.symm hzw (fun a ha => hD a ha.symm)
  · exact spin_sus hδ ht hU hμ hβ hc hv hxy hzw.symm (fun a ha b hb => hD a ha b hb.symm)
  exact spin_sus hδ ht hU hμ hβ hc hv hxy.symm hzw.symm (fun a ha b hb => hD a ha.symm b hb.symm)

theorem flux_sum (i : I) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hD : ∀ x y, p x ≠ 0 → q y ≠ 0 → ∀ a, a = x ∨ a = x+δ i →
       ∀ b, b = y ∨ b = y+δ i → v b - v a ≤ -D) :
    β * |sus ((-β) • H δ t U μ) (fluxOp δ t i q) (fluxOp δ t i p)| ≤
      t * (∑ x, p x) * (t * (∑ x, q x) *
        (2*(2*(2048 * Z δ t U μ β * Real.exp (-2*D) / U)))) := by
  have hd (x : X) : x ≠ x+δ i := fun he => hδ.nz i (add_left_cancel (he.symm.trans (add_zero x).symm))
  apply mass_bound ht hβ hp
  intro x hx
  rw [sus_swap]
  apply mass_bound ht hβ hq
  intro y hy
  rw [sus_swap]
  exact flux_pair hδ ht hU hμ hβ hc hv (hd x) (hd y) (hD x y hx hy)

end AH.Wire
