module

public import Pairing.DyadicTests
public import Pairing.SizeRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A stretched exponential pays for every polynomial physical radius and prefactor -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

open Census.Group.Heat.Motion Filter Topology
variable {b c : ℝ}

theorem round (r : ℕ) : ∃ l : ℕ, r+1 ≤ 2^l ∧ (2:ℝ)^(l+1) ≤ 4*((r:ℝ)+1) := by
  refine ⟨Nat.log 2 (r+1)+1,(Nat.lt_pow_succ_log_self (by decide) _).le,?_⟩
  have ht : (2:ℝ)^(Nat.log 2 (r+1)) ≤ (r:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero r)
  rw [pow_succ,pow_succ _ (Nat.log ..)]
  linarith only [ht]

theorem polynomial (hp : 0 < p) (hb : 0 ≤ b) (j k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (r:ℝ)+1 ≤ c*(m:ℝ)^k →
      ∃ l : ℕ, r+1 ≤ 2^l ∧ b*(m:ℝ)^j*Real.exp (-(fourth m)) ≤ p^(2*l+2) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt p⁻¹ (by norm_num : (1:ℝ) < 2)
  filter_upwards [fourth_event (b*(4*c)^(2*N)) (j+k*(2*N))] with m hm
  intro r hr
  obtain ⟨l,hl,he⟩ := round r
  refine ⟨l,hl,?_⟩
  have ha : (p⁻¹)^(2*l+2) ≤ (4*(c*(m:ℝ)^k))^(2*N) := by
    apply (pow_le_pow_left₀ (by positivity) hN.le _).trans
    rw [← pow_mul,show N*(2*l+2) = (l+1)*(2*N) by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (he.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) _
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (p^_),
    ← div_le_iff₀ (by positivity),div_eq_mul_inv,← inv_pow]
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b*(m:ℝ)^j)).trans
  rw [pow_add,pow_mul (m:ℝ) k] at hm
  rw [← mul_assoc (4:ℝ),mul_pow]
  exact le_trans (le_of_eq (by ring)) hm

end Dyadic

end AH.Veil
