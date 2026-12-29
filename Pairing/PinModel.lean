module

public import Pairing.Pins
public import Pairing.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Joint record representation for the microscopic attractive model -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace

variable {X I : Type} [Fintype X]

def pin (p : X × Bool) : Single X := if p.2 then occ p.1 else 1 - occ p.1

theorem holes {ι : Type} [DecidableEq ι] (A : SqR ι) :
    (1-A) ⊗ₖ (1-A) = 1 - A ⊗ₖ 1 - 1 ⊗ₖ A + A ⊗ₖ A := by
  rw [← one_kronecker_one]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply,Matrix.sub_apply,Matrix.add_apply]
  ring

theorem pins_sum (X : Type) [Fintype X] :
    ∑ a : X × Bool, pin a ⊗ₖ pin a =
    (Fintype.card X:ℝ) • (1 : Op X) - (∑ x : X, occ x) ⊗ₖ 1 -
      1 ⊗ₖ (∑ x : X, occ x) + (2:ℝ) • ∑ x : X, occ x ⊗ₖ occ x := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,pin,Bool.false_eq_true,↓reduceIte,holes,
    sum_add_distrib,sum_sub_distrib,Finset.sum_const,card_univ,
    sum_kron,kron_sum,Nat.cast_smul_eq_nsmul,two_smul]
  abel

abbrev Record (X : Type) (n : ℕ) := Fin n → Option (X × Bool)

def mass (U β : ℝ) {n : ℕ} (R : Record X n) :=
  weight (rates (β*U/2) (β*U/2 * Fintype.card X) (dt n)) R

theorem mass_nonneg (X : Type) [Fintype X] {U β : ℝ} (hU : 0 ≤ U) (hβ : 0 ≤ β) :
    ∀ᶠ n in atTop, ∀ R : Record X n, 0 ≤ mass U β R := by
  filter_upwards [rates_nn (α := X × Bool) (r := β*U/2) (by positivity)
    (β*U/2 * Fintype.card X)] with n hn
  exact fun R => weight_nonneg hn R

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem pin_generator :
    generator (oneColor δ t (μ+U/2) β) (β*U/2) pin -
      (β*U/2 * Fintype.card X) • (1 : Op X) = (-β) • H δ t U μ := by
  rw [← generator_eq]
  simp only [oneColor,generator,pins_sum,add_kronecker,kronecker_add,
    smul_kronecker,kronecker_smul]
  module

def record {n : ℕ} (R : Record X n) : Letter (Bits X) :=
  chain (letters (oneColor δ t (μ+U/2) β) (oneSkew δ t i) pin (dt n)) n R

def signal (C : Single X) (n : ℕ) :=
  ∑ R : Record X n, mass U β R * ((record δ t U μ β i R).val*C).trace^2

def variance (n : ℕ) :=
  ∑ R : Record X n, mass U β R * (record δ t U μ β i R).dot.trace^2

theorem pin_limit (C : Single X) :
    Tendsto (signal δ t U μ β i C) atTop (𝓝 (heat δ t U μ β * (C ⊗ₖ C)).trace) ∧
    Tendsto (variance δ t U μ β i) atTop
      (𝓝 (Wire.sus ((-β) • H δ t U μ) (skew δ t i true) (skew δ t i false))) := by
  have hd := kernel_letters_deriv (oneColor δ t (μ+U/2) β) (oneSkew δ t i) pin
    (β*U/2) (β*U/2 * Fintype.card X)
  rw [pin_generator,← skew_up,← skew_down] at hd
  exact record_limit hd (kernel_letters_zero ..) C

theorem mass_limit :
    Tendsto (signal δ t U μ β i 1) atTop (𝓝 (Z δ t U μ β)) := by
  simpa only [one_kronecker_one,mul_one,Z] using (pin_limit δ t U μ β i 1).1

theorem signal_limit (x y : X) :
    Tendsto (fun n => signal δ t U μ β i (transfer x y) n / signal δ t U μ β i 1 n)
      atTop (𝓝 (G δ t U μ β x y)) := by
  rw [G,avg,pair_tensor]
  exact (pin_limit δ t U μ β i _).1.div (mass_limit δ t U μ β i) (Z_pos ..).ne'

theorem cross {ι : Type} [Fintype ι] [DecidableEq ι] (K A B : SqR ι) :
    form K (A+B) - form K (A-B) = 4 * Wire.sus K B A := by
  change Wire.sus K (A+B) (A+B) - Wire.sus K (A-B) (A-B) = _
  rw [Wire.sus_add,Wire.sus_swap K (A+B) A,Wire.sus_swap K (A+B) B,
    Wire.sus_add,Wire.sus_add,Wire.sus_sub',Wire.sus_sub,Wire.sus_sub,Wire.sus_swap K A B]
  ring

theorem difference {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    stiffness δ t U μ β i L - response δ t U μ β i true L =
      β * Wire.sus ((-β) • H δ t U μ) (skew δ t i true) (skew δ t i false) /
        (Z δ t U μ β * Fintype.card X) := by
  rw [stiffness,response_eq _ _ _ _ _ _ _ hL hβ,response_eq _ _ _ _ _ _ _ hL hβ,
    ← sub_div,add_sub_add_left_eq_sub,← sub_div,← mul_sub]
  simp only [current,Bool.false_eq_true,↓reduceIte,cross]
  have hz := Z_pos δ t U μ β
  have hv : 0 < (Fintype.card X:ℝ) := by positivity
  field_simp

theorem variance_limit {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    Tendsto (fun n => β * variance δ t U μ β i n /
      (signal δ t U μ β i 1 n * Fintype.card X)) atTop
      (𝓝 (stiffness δ t U μ β i L - response δ t U μ β i true L)) := by
  rw [difference _ _ _ _ _ _ hL hβ]
  have hz := Z_pos δ t U μ β
  exact ((pin_limit δ t U μ β i 1).2.const_mul β).div
    ((mass_limit δ t U μ β i).mul_const _) (by positivity)

end AH.Records
