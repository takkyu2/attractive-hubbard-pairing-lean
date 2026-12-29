module

public import Pairing.CensusPin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The price of holding a local occupation is independent of its spin pattern -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Census
open GibbsTrace Records Wire

variable {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) {δ : I → X} (hs : Simple δ) (t : ℝ) {U μ β : ℝ}
  (hμ : μ ≤ -U/2) (hβ : 0 < β)

def idle (J : Type) [Fintype J] (a u : ℝ) := Real.exp (-u*(a*Fintype.card J))

theorem idle_power (J : Type) [Fintype J] (a : ℝ) {N : ℕ} (hn : 0 < N) :
    (idle J a (dt N))^N = Real.exp (-a*Fintype.card J) := by
  rw [idle,← Real.exp_nat_mul,dt,← mul_assoc,mul_neg,mul_inv_cancel₀ (by positivity)]
  simp

include hs hμ hβ in
theorem priced_held :
    ∀ᶠ N : ℕ in atTop, ∀ z, ∀ m : ℕ, N = m+m →
    Priced m (2*Z δ t U μ β) (idle J (β*U/2) (dt N))
      (select e z * visible e δ t U μ β (dt N) none * select e z) := by
  rw [Filter.eventually_all]
  intro z
  let A := H δ t U μ
  let a := β*U/2
  let B := A + (U/2*(even z).card) • (1 : Op X)
  have hd : HasDerivAt (fun u : ℝ => stepM B (u*β)) ((-β) • A -
      (a*(even z).card) • (1 : Op X)) 0 := by
    have he := (((hasDerivAt_id' (0:ℝ)).mul_const β).smul_const (-B)).const_add (1 : Op X)
    rw [one_mul] at he
    rw [show (-β) • A - (a*(even z).card) • (1 : Op X) = β • (-B) by unfold B a; module]
    exact he
  have he := keep_limit (select_sq e z) (by simp [stepM]) hd
  have hz := Z_pos δ t U μ β
  have hb : Real.exp (-(a*(even z).card)) * subZ A (select e z) β <
      Real.exp (-a*Fintype.card J) * (2*Z δ t U μ β) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (shifted_slice e z hs t hμ hβ)
      (Real.exp_pos _).le)
    rw [← mul_assoc,← Real.exp_add,← split_card z,Nat.cast_add]
    rw [show -(a*(even z).card) + -(β*U/2)*(odd z).card =
      -a*((even z).card + ((odd z).card:ℝ)) by unfold a; ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hz]) (Real.exp_pos _)
  have hs' : B.IsSymm := (H_symm ..).add (isSymm_one.smul _)
  filter_upwards [he.eventually (gt_mem_nhds hb),eventually_gt_atTop (0:ℕ)] with N hN hn m hm
  rw [held]
  apply priced_symm _ (p := idle J a (dt N))
    (compression_symm (step_symm B hs' _) (select_symm e z)) (Real.exp_pos _)
  rw [← hm,idle_power J a hn]
  exact hN.le

end AH.Census
