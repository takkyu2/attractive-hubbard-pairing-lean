module

public import Pairing.CurveMask
public import Pairing.RelativeGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-color weights under a prescribed geometric erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore


private theorem exp_sq {x : ℝ} (hx : x ≠ 0) :
    Real.exp (2*Real.log x) = x^2 := by
  rw [← Real.log_abs,two_mul,Real.exp_add,← sq,Real.exp_log (abs_pos.mpr hx),sq_abs]

theorem square_price {σ : Type} {x y c ε a : ℝ} {q : σ → ℝ} {E : Finset σ}
    (hy : y ≠ 0) (hq : ∀ i ∈ E, q i ≠ 0) (ha : 0 ≤ a)
    (hh : |(Real.log x - Real.log y) - ((∑ i ∈ E, Real.log (q i)) + c)| ≤ ε) :
    a * x^2 ≤ (∏ i ∈ E, (q i)^2) * Real.exp (2*c+2*ε) * (a * y^2) := by
  by_cases hx : x = 0
  · rw [hx]
    have hf : 0 ≤ ∏ i ∈ E, (q i)^2 := prod_nonneg fun _ _ => sq_nonneg _
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have he := Real.exp_le_exp.mpr
    (show 2*Real.log x ≤ 2*(∑ i ∈ E, Real.log (q i)) + (2*c+2*ε) + 2*Real.log y by
      linarith only [(abs_le.mp hh).2])
  rw [exp_sq hx,Real.exp_add,Real.exp_add,exp_sq hy,mul_sum,Real.exp_sum] at he
  have hp : ∏ i ∈ E, Real.exp (2 * Real.log (q i)) = ∏ i ∈ E, (q i)^2 :=
    prod_congr rfl fun i hi => exp_sq (hq i hi)
  rw [hp] at he
  exact (mul_le_mul_of_nonneg_left he ha).trans_eq (by ring)

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {δ : I → X} {t U μ β : ℝ} {i : I}

def original (δ : I → X) (t U μ β : ℝ) (i : I) (T : Record X N) :=
  Records.mass U β T * (spacetime δ t U μ β i T).det^2

def forced {κ : Type} [Fintype κ] (δ : I → X) (t U μ β : ℝ) (i : I)
    (f h : κ → Point X I N) (T : Record X N) :=
  Records.mass U β T * (force (spacetime δ t U μ β i T) f h).det^2

variable {κ : Type} [Fintype κ] {f h : κ → Point X I N}

theorem forced_nn (hp : 0 ≤ Records.mass U β T) : 0 ≤ forced δ t U μ β i f h T :=
  mul_nonneg hp (sq_nonneg _)

theorem paired_price {σ : Type} {q : σ → ℝ} {E : Finset σ} {T' : Record X N} {c ε : ℝ}
    (hd : sameClock T T') (hp : 0 ≤ Records.mass U β T) (hq : ∀ j ∈ E, q j ≠ 0)
    (hy : (force (spacetime δ t U μ β i T') f h).det ≠ 0)
    (hh : |(Real.log (spacetime δ t U μ β i T).det -
      Real.log (force (spacetime δ t U μ β i T') f h).det) -
      ((∑ j ∈ E, Real.log (q j)) + c)| ≤ ε) :
    original δ t U μ β i T ≤ (∏ j ∈ E, (q j)^2) * Real.exp (2*c+2*ε) *
      forced δ t U μ β i f h T' := by
  unfold original forced
  rw [← hd.mass_eq]
  exact square_price hy hq hp hh

end AH.Sweep.Panel
