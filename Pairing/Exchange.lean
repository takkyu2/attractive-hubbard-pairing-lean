module

public import Pairing.Hop
public import Pairing.Planar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

/-!
# Exchange-scale algebraic upper bound

Use the variational principle at the *tilted* Gibbs state and a local
single-occupancy estimate there. The chemical potential is held fixed.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
namespace AH
open GibbsTrace

section Trace
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : SqR ι} {β k : ℝ}

theorem total_comparison (ha : A.IsSymm) (hb : B.IsSymm) (hβ : 0 < β)
    (h : β * ev B β (A-B) ≤ k) : total B β ≤ Real.exp k * total A β := by
  have hz := total_pos ha.eq β
  have hw := total_pos hb.eq β
  rw [← div_le_iff₀ hz, ← Real.log_le_log_iff (div_pos hw hz) (Real.exp_pos _),
    Real.log_div hw.ne' hz.ne', Real.log_exp]
  have he : pot A β - pot B β ≤ ev B β (A-B) :=
    pot_comparison hb.eq ha.eq hβ
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_left he hβ.le)
  rw [pot,pot,mul_sub,mul_div_cancel₀ _ hβ.ne',mul_div_cancel₀ _ hβ.ne']
  exact le_of_eq (by ring)
end Trace

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] (δ : I → X)
variable {t U μ β : ℝ} (v : X → ℝ)

def boosted (a : Arc X I) := Real.cosh (grad δ v a)

omit [Fintype X] [Fintype I] in
theorem boosted_rev (a : Arc X I) : boosted δ v (rev a) = boosted δ v a := by
  rw [boosted,grad_rev,Real.cosh_neg]; rfl

omit [Fintype X] [Fintype I] in
theorem boosted_cap (hv : ∀ a, |grad δ v a| ≤ 1) (a : Arc X I) : |boosted δ v a| ≤ 2 := by
  rw [boosted,abs_of_pos (Real.cosh_pos _)]
  have e := pow_le_pow_left₀ (abs_nonneg _) (hv a) 2
  rw [sq_abs] at e
  linarith [Planar.cosh_loss (hv a)]

theorem electric_cost (t U μ : ℝ) :
    H δ t U μ - electric δ t U μ (boosted δ v) = t • tiltCost δ v := by
  have e : walk δ (boosted δ v) = kinetic δ + tiltCost δ v := by
    have k : kinetic δ = walk δ (fun _ => 1) := by simp only [walk, one_smul, bond, kinetic]
    rw [k, tiltCost, walk_add]
    simp only [add_sub_cancel]
    rfl
  rw [electric, e, H]
  module

theorem tilted_eq (t U μ β : ℝ) :
    symmPart (gauge (potential v) ((-β) • H δ t U μ)) =
      (-β) • electric δ t U μ (boosted δ v) := by
  rw [symm_gauge, ← smul_smul, ← electric_cost δ v t U μ]
  module

theorem boost_energy (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hv : ∀ a, |grad δ v a| ≤ 1) (he : ∀ a, dst δ a ≠ src δ a) :
    ev (electric δ t U μ (boosted δ v)) β (tiltCost δ v) ≤
      4 * defectRadius (Fintype.card I) t U β * Dirichlet δ v := by
  rw [tiltCost, walk, ev_sum, Dirichlet, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [ev_smul,mul_comm (4*_)]
  have e := bond_thermal δ ht hU hμ hβ (boosted_rev δ v) (boosted_cap δ v hv) a (he a)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans e)
    (sub_nonneg.mpr (Real.one_le_cosh _))).trans (mul_le_mul_of_nonneg_right
      (Planar.cosh_loss (hv a)) (by have := radius_nn (Fintype.card I) ht hU.le β; positivity))

def tiltRate (d : ℕ) (t U β : ℝ) := 64*t/U + 384*d*β*scale t U

theorem exchange_trace (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hv : ∀ a, |grad δ v a| ≤ 1) (he : ∀ a, dst δ a ≠ src δ a) :
    (exp (symmPart (gauge (potential v) ((-β) • H δ t U μ)))).trace ≤
      Real.exp (tiltRate (Fintype.card I) t U β * Dirichlet δ v) * Z δ t U μ β := by
  rw [tilted_eq]
  apply total_comparison (H_symm δ t U μ) (electric_symm δ t U μ (boosted_rev δ v)) hβ
  rw [electric_cost δ v, ev_smul, ← mul_assoc]
  have e := mul_le_mul_of_nonneg_left (boost_energy δ v ht hU hμ hβ hv he) (mul_nonneg hβ.le ht)
  rw [← mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_right (radius_cost _ ht hU hβ)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem exchange_gauge (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hv : ∀ a, |grad δ v a| ≤ 1) (he : ∀ a, dst δ a ≠ src δ a) (x y : X) :
    G δ t U μ β x y ≤ Real.exp (2*(v x-v y) + tiltRate (Fintype.card I) t U β * Dirichlet δ v) := by
  rw [G, avg, div_le_iff₀ (Z_pos _ _ _ _ _), heat, (shift_pair v x y).exp_insert,
    Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (insertion (pair_bound x y) zero_le_one _).trans ?_
  rw [one_mul]
  exact exchange_trace δ v ht hU hμ hβ hv he

namespace Planar
variable {n : ℕ}

def exchangeExponent (t U β : ℝ) := 1/(16*(1+tiltRate 2 t U β))

theorem exchange_upper (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (x y : Plane n) :
    G (square n) t U μ β x y ≤ (1 + (R (y-x) : ℝ)) ^ (-exchangeExponent t U β) := by
  let u := 2 * exchangeExponent t U β
  let d := R (y-x)
  have hp : 0 ≤ tiltRate 2 t U β := by unfold tiltRate scale; positivity
  have he : 0 < exchangeExponent t U β := by unfold exchangeExponent; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hc : 8 * tiltRate 2 t U β * u ≤ 1 := by
    unfold u exchangeExponent
    field_simp
    linarith
  have hu₁ : u ≤ 1 := by
    unfold u exchangeExponent
    field_simp
    linarith
  have hv : ∀ a, |grad (square n) (fun z => shellField d u (z-x)) a| ≤ 1 := by
    intro a
    rw [grad_origin]
    exact shell_bound _ hu hu₁ _
  have hne : ∀ a, AH.dst (square n) a ≠ AH.src (square n) a := fun a => (src_ne_dst a).symm
  refine (exchange_gauge _ _ ht hU hμ hβ hv hne x y).trans ?_
  rw [energy_origin, sub_self, Fintype.card_bool, Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have eh : shellField d u (0 : Plane n) - shellField d u (y-x) = -(u * harmonicSum d) := by
    rw [← shell_height, neg_sub]
  have es : Dirichlet (square n) (shellField d u) ≤ 8 * u ^ 2 * harmonicSum d :=
    shell_energy n d u
  rw [eh]
  have h₁ := mul_le_mul_of_nonneg_left es hp
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg hu (harmonic_nonneg d))
  have h₃ := mul_le_mul_of_nonneg_left (harmonic_log d) he.le
  change _ ≤ Real.log (1+(d:ℝ)) * (-exchangeExponent t U β)
  unfold u at *
  linarith only [h₁,h₂,h₃]

end Planar
end AH
