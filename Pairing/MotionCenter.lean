module

public import Pairing.MotionPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The linear tilt keeps the entire real part of the generator unchanged -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}

theorem drift_symbol (p : I → ℝ) (k : Torus I L) :
    symbol g (drift p) k - (intensity (drift p) : ℂ) =
      -(dispersion k:ℂ) + ∑ i, (2*(p i:ℂ))*slope (ZMod.stdAddChar (k i)) := by
  have he (j : I) : g.lay.symm (δ j) = axis L j := by rw [← g.along,g.lay.symm_apply_apply]
  have h (i : I) : ∑ b, (drift p (i,b) : ℂ) * mode g k (AH.offset δ (i,b)) =
      (2-(↑(‖ZMod.stdAddChar (k i)-1‖^2) : ℂ)) +
        (2*(p i:ℂ))*slope (ZMod.stdAddChar (k i)) := by
    rw [Fintype.sum_bool,← modesum (show ‖ZMod.stdAddChar (k i)‖ = 1 from Circle.norm_coe _)]
    simp only [drift,AH.offset,Bool.false_eq_true,↓reduceIte,mode,map_neg,he,← wave_conj,
      wave_axis,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_neg,slope]
    ring
  rw [drift_total,symbol,Fintype.sum_prod_type]
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,dispersion,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

theorem centered (k : Torus I L) (hv : ∀ i, 2*T*p i = (v i:ℝ)) :
    exactFactor g (drift p) k T = (Real.exp (-T * dispersion k) : ℂ) * phase v k := by
  have he (i : I) : (T:ℂ) * (2*(p i:ℂ)) = (v i : ℂ) := by
    rw [← Complex.ofReal_intCast,← hv]
    push_cast
    ring
  rw [exactFactor,drift_symbol,mul_add,Complex.exp_add,Finset.mul_sum,Complex.exp_sum,phase,
    Complex.ofReal_exp]
  congr 1
  · push_cast; ring_nf
  exact prod_congr rfl fun i _ => by rw [← mul_assoc,he,Complex.exp_int_mul]

end AH.Census.Group.Heat.Motion
