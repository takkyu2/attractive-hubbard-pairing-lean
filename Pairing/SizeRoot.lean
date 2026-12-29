module

public import Pairing.SizeGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An intermediate exponential length for planar separation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

def fourth (m : ℕ) := Real.sqrt (Real.sqrt m)

theorem fourth_nn (m : ℕ) : 0 ≤ fourth m := Real.sqrt_nonneg _

theorem fourth_pow (m : ℕ) : fourth m ^ 4 = (m:ℝ) := by
  rw [fourth,show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fourth_large (h : 1 ≤ x₀) : 1 ≤ fourth m := by
  by_contra! he
  have ht := pow_lt_one₀ (fourth_nn m) he (show (4:ℕ) ≠ 0 by decide)
  rw [fourth_pow] at ht
  exact ht.not_ge h

theorem fourth_le (h : 1 ≤ x₀) : fourth m ≤ x₀ :=
  (le_self_pow₀ (fourth_large h) (show (4:ℕ) ≠ 0 by decide)).trans_eq (fourth_pow m)

theorem fourth_top : Tendsto fourth atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem fourth_event (c : ℝ) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^n ≤ Real.exp (fourth m) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4*n)).const_mul c).comp fourth_top
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with j hj
  change c*(fourth j^(4*n)*Real.exp (-fourth j)) ≤ 1 at hj
  rwa [pow_mul,fourth_pow,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hj

theorem zone.runway (h : zone m σ) (hm : 1 ≤ x₀)
    (hl : x₀^8 ≤ Real.exp (fourth m)) : x₀^8*Real.exp (fourth m) ≤ σ := by
  apply (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [fourth_le hm,hm])).trans h.1

end AH.Census.Group.Heat.Motion
