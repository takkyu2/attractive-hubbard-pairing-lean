module

public import Pairing.MotionSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the linear Fourier phase at the mean site -/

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

def project (v : I → ℤ) := g.lay fun i => (v i : ZMod L)

def phase (v : I → ℤ) (k : Torus I L) :=
  ∏ i, Complex.exp (slope (ZMod.stdAddChar (k i))) ^ (v i)

theorem phase_norm (v : I → ℤ) (k : Torus I L) : ‖phase v k‖ = 1 := by
  simp [phase,norm_prod,norm_zpow,slope_unit]

theorem projected_mode (v : I → ℤ) (k : Torus I L) :
    mode g k (project g v) = ∏ i, ZMod.stdAddChar (k i) ^ v i := by
  rw [mode,project,g.lay.symm_apply_apply,wave]
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih,mul_comm (k i),
      ← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow]

theorem offset_phase (k : Torus I L) (hv : ∀ i, |(v i:ℝ)| ≤ q) :
    ‖phase v k - mode g k (project g v)‖ ≤ (2*q) * dispersion k := by
  rw [projected_mode,phase,dispersion,Finset.mul_sum]
  apply (contractions _ _ _).trans
  · apply sum_le_sum
    intro i _
    have he : ‖ZMod.stdAddChar (k i)‖ = 1 := Circle.norm_coe _
    apply (zpow_error (slope_unit _) he _).trans
    exact (mul_le_mul (hv _) (slope_error he) (norm_nonneg _)
      ((abs_nonneg _).trans (hv i))).trans_eq (by ring)
  · intro i; rw [norm_zpow,slope_unit,_root_.one_zpow]
  intro i; rw [norm_zpow,show ‖ZMod.stdAddChar (k i)‖ = 1 from Circle.norm_coe _,_root_.one_zpow]

def drift (p : I → ℝ) (j : Dir I) := 1 + AH.offset p j

theorem drift_total (p : I → ℝ) : intensity (drift p) = 2*d₀ := by
  unfold intensity
  rw [Fintype.sum_prod_type]
  have he (i : I) : ∑ b, drift p (i,b) = 2 := by
    rw [Fintype.sum_bool]; simp [drift,AH.offset]; ring
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_comm]

omit [Fintype I] in
theorem drift_range (hp : ∀ i, |p i| ≤ q) (j : Dir I) :
    1-q ≤ drift p j ∧ drift p j ≤ 1+q := by
  rcases j with ⟨i,b⟩
  have h := abs_le.mp (hp i)
  cases b <;> simp only [drift,AH.offset,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith only [h.1,h.2]

end AH.Census.Group.Heat.Motion
