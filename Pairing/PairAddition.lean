module

public import Pairing.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

/-!
# Thermal cost of inserting a pair

Even the elementary local insertion is useful. It lets the high-energy
thermal tail be compared with the density uniformly in volume.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X]

theorem ad_n_b (z : X) : ad (N X) (b z) = -b z - b z := by
  rw [N,ad_sum,sum_eq_single z]
  · rw [ad, Matrix.add_mul, Matrix.mul_add,num_b,num_b,b_num,b_num]; abel
  · intro x _ hx
    rw [ad,((num_b_ne false hx).add_left (num_b_ne true hx)).eq,sub_self]
  simp

theorem ad_d_b (z : X) : ad (double X) (b z) = -b z := by
  rw [double,ad_sum,sum_eq_single z]
  · rw [ad,mul_assoc,num_b,mul_zero,← mul_assoc,b_num,b_num,zero_sub]
  · intro x _ hx
    rw [ad,((num_b_ne false hx).mul_left (num_b_ne true hx)).eq,sub_self]
  simp

theorem disjoint_b (s : Bool) {x z : X} (y : X) (h : x ≠ z) : ad (hop s x y) (b z) = 0 := by
  rw [b,ad_mul',hop_ad,hop_ad]
  simp [h.symm]

theorem b_local (z : X) : LocalAt z (b z) :=
  ⟨b_bound _,fun r _ y h _ => disjoint_b r y h⟩

variable [AddCommGroup X] [Fintype I] (δ : I → X) {t U μ β : ℝ}

omit [Fintype X] [Fintype I] in
theorem edge_distinct (hδ : ∀ i, δ i ≠ 0) (e : Arc X I) : dst δ e ≠ src δ e := by
  rcases e with ⟨⟨x,i⟩,p⟩
  have h : x + δ i ≠ x := by simpa using hδ i
  cases p
  · exact h
  · exact h.symm

theorem ad_H_b (t U μ : ℝ) (z : X) :
    ad (H δ t U μ) (b z) = (-t) • ad (kinetic δ) (b z) + (U+2*μ) • b z := by
  rw [H,ad_sub,ad_sub,ad_smul,ad_smul,ad_smul,ad_n_b,ad_d_b]
  module

theorem pair_cost_bond (hδ : ∀ i, δ i ≠ 0)
    (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β) (z : X) (e : Arc X I) :
    avg δ t U μ β (ad (bond δ e) (b z) * (b z)ᵀ) ≤
      8 * defectRadius (Fintype.card I) t U β * incidence δ z e := by
  have h := edge_distinct δ hδ e
  have ho : OddAt (dst δ e) (bond δ e) := (odd_hop false h).add (odd_hop true h)
  have h₁ := (ho.commutator (even_b z _)).mul_right (even_bt z _)
  have hs := incidence_nn δ z e
  have hr : 0 ≤ 4 * incidence δ z e := by positivity
  have hb := (incident_ad δ (b_local z) e).mul (b_bound z).transp hr zero_le_one
  rw [mul_one] at hb
  exact ((le_abs_self _).trans (h₁.cap δ hb hr ht hU hμ hβ)).trans_eq (by ring)

theorem pair_cost_walk (hδ : ∀ i, δ i ≠ 0)
    (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β) (z : X) :
    avg δ t U μ β (ad (kinetic δ) (b z) * (b z)ᵀ) ≤
      32 * Fintype.card I * defectRadius (Fintype.card I) t U β := by
  change avg _ _ _ _ _ (ad (∑ e, bond δ e) _ * _) ≤ _
  rw [ad_sum, Finset.sum_mul,avg_sum]
  refine (sum_le_sum fun e _ => pair_cost_bond δ hδ ht hU hμ hβ z e).trans_eq ?_
  rw [← Finset.mul_sum,incidence_mass]
  ring

def localCost (d : ℕ) (t U μ β : ℝ) :=
  -(U+2*μ) + 32*d*t*defectRadius d t U β

theorem pair_cost (hδ : ∀ i, δ i ≠ 0)
    (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β) (z : X) :
    avg δ t U μ β (b z * ad (H δ t U μ) (b z)ᵀ) ≤ localCost (Fintype.card I) t U μ β := by
  have e : (ad (H δ t U μ) (b z)ᵀ)ᵀ = -ad (H δ t U μ) (b z) := by
    rw [ad,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,
      (H_symm ..).eq,ad,neg_sub]
  have hv : avg δ t U μ β (b z * (b z)ᵀ) ≤ 1 := by
    rw [avg_ev]; exact ev_bound (H_symm ..) ((b_bound _).unit_mul (b_bound _).transp) _
  rw [← avg_t,transpose_mul,e,ad_H_b,← neg_one_smul ℝ, Matrix.smul_mul,avg_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,avg_add,avg_smul,avg_smul,localCost]
  linarith only [mul_le_mul_of_nonneg_left (pair_cost_walk δ hδ ht hU hμ hβ z) ht,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ -(U+2*μ) by linarith)]

theorem density_insertion (hδ : ∀ i, δ i ≠ 0)
    (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β) :
    Real.exp (-(β * (2 * localCost (Fintype.card I) t U μ β))) / 2 ≤ density δ t U μ β := by
  let k := localCost (Fintype.card I) t U μ β
  have hk : 0 ≤ k := add_nonneg (by linarith)
    (mul_nonneg (by positivity) (radius_nn _ ht hU.le _))
  by_cases hd : 1/2 ≤ density δ t U μ β
  · exact le_trans (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by change 0 ≤ β * (2*k); positivity))) (by norm_num)) hd
  have hv : 1/2 ≤ avg δ t U μ β (b 0 * (b 0)ᵀ) := by
    rw [pair_empty,avg_add,avg_sub,avg_one,← local_density,← show G δ t U μ β 0 0 =
      avg δ t U μ β (pair 0 0) by rfl]
    linarith only [hd,pair_pos δ t U μ β 0]
  have ha := H_symm δ t U μ
  have h := Gibbs_change ha.eq ha.eq (b 0)ᵀ hβ (2*k)
  rw [add_sub_cancel_right,transpose_transpose,← ad,← ev,← ev,← ev,← avg_ev,← avg_ev,
    ← avg_ev] at h
  have he : 1/2 ≤ Real.exp (β*(2*k)) * density δ t U μ β := by
    have hp : avg δ t U μ β ((b 0)ᵀ * b 0) ≤ density δ t U μ β := by
      change G δ t U μ β 0 0 ≤ _
      linarith only [G_le δ t U μ β 0 0,density_pos δ t U μ β]
    have hc : avg δ t U μ β (b 0 * ad (H δ t U μ) (b 0)ᵀ) ≤ k :=
      pair_cost δ hδ ht hU hμ hβ 0
    linarith only [h, mul_le_mul_of_nonneg_left hc hβ.le,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+β*(2*k) by positivity),
      mul_le_mul_of_nonneg_left hp (Real.exp_pos (β*(2*k))).le]
  rw [Real.exp_neg,← one_div,div_right_comm,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact he

end AH
