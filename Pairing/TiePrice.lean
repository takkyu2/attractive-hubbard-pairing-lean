module

public import Pairing.TieKit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full activity including all integer heights is exponentially small -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable {d : I → ℕ} {κ γ : ℝ}

def penalty (d : I → ℕ) (γ : ℝ) (i : I) := Real.exp (-γ*d i)

structure Control (d : I → ℕ) (κ γ : ℝ) : Prop where
  size : ∀ i, 1 ≤ d i
  scale : 0 < κ
  rate : 0 ≤ γ
  edges : ∀ i, ((K.used i).card:ℝ) ≤ κ*d i
  mass : ∀ i x, K.takes i x → (G.h:ℝ)^2/κ*d i ≤ square (K.used i) x
  fuel : κ*(max G.unitCost 0+2)+γ+1 ≤ G.ζ/4*((G.h:ℝ)^2/κ)
  adjacent : ∀ (U : Finset I) i, ∑ j ∈ U.filter (fun j => ¬K.apart i j),
    penalty d γ j ≤ κ*d i
  located : ∀ (U : Finset I) e, ∑ j ∈ U.filter (fun i => e ∈ K.ready i), penalty d γ j ≤ 1/4

variable {G K}
theorem Control.activity (h : K.Control G d κ γ) (ht : t ∈ base G.n) (i : I) :
    (K.system G t).amount i ≤ Real.exp
      (-γ*d i - κ*d i - (K.used i).card - 1) := by
  refine Pays.le G.law (K.pays G ht i) fun x => ?_
  by_cases hx : K.takes i x
  · have he := h.edges i
    have h₁ := mul_le_mul_of_nonneg_right (h.fuel) (Nat.cast_nonneg (α := ℝ) (d i))
    have h₂ := mul_le_mul_of_nonneg_left (h.mass i x hx)
      (div_nonneg G.hz.le (by norm_num : (0:ℝ) ≤ 4))
    have h₃ := (mul_le_mul_of_nonneg_left (le_max_left G.unitCost 0)
      (Nat.cast_nonneg (α := ℝ) (K.used i).card)).trans
        (mul_le_mul_of_nonneg_right he (le_max_right ..))
    refine (K.pay_input G ht i x).trans (Real.exp_le_exp.mpr ?_)
    linarith [show (1:ℝ) ≤ d i by exact_mod_cast h.size i]
  rw [sample,ite_eq_right hx]
  exact (Real.exp_pos _).le

theorem Control.small (h : K.Control G d κ γ) (ht : t ∈ base G.n) :
    (K.system G t).Small (penalty d γ) := by
  refine ⟨fun _ => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.rate) (Nat.cast_nonneg _)),
    ?_,h.located⟩
  intro U i _
  have h₀ : U \ (K.system G t).near U i = U.filter (fun j => ¬K.apart i j) := by
    ext j
    rw [mem_sdiff,Cluster.System.near,mem_filter,mem_filter]
    change (j ∈ U ∧ ¬(j ∈ U ∧ K.apart i j)) ↔ _
    tauto
  rw [h₀,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he (K.used i).card
  rw [← Real.exp_nat_mul,mul_one] at hv
  refine (mul_le_mul (mul_le_mul (mul_le_mul (h.activity ht i) hv (by positivity)
    (Real.exp_pos _).le) (Real.exp_le_exp.mpr (h.adjacent U i)) (Real.exp_pos _).le
    (by positivity)) he (by norm_num) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,penalty,Real.exp_le_exp]
  linarith

end Kit
end AH.Tie
