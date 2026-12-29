module

public import Pairing.MotionUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit Fourier error for a finite mesh of unequal bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

theorem contractions {A : Type} (S : Finset A) {f g : A → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖(∏ a ∈ S, f a) - ∏ a ∈ S, g a‖ ≤ ∑ a ∈ S, ‖f a - g a‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hp : ‖∏ a ∈ S, g a‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hg _
    rw [show f i * (∏ a ∈ S, f a) - g i * ∏ a ∈ S, g a =
      (f i-g i) * (∏ a ∈ S, g a) + f i * ((∏ a ∈ S, f a) - ∏ a ∈ S, g a) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ih)

def exactFactor (r : Dir I → ℝ) (k : Torus I L) (t : ℝ) :=
  Complex.exp ((t:ℂ) * (symbol g r k - intensity r))

theorem exact_le (hr : ∀ j, 0 ≤ r j) (ht : 0 ≤ t) (k : Torus I L) :
    ‖exactFactor g r k t‖ ≤ 1 := by
  rw [exactFactor,Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr
    ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (symbol_le g hr k))))

theorem one_error (hr : ∀ j, 0 ≤ r j) (ht : 0 ≤ t)
    (hu : t*intensity r ≤ 1) (k : Torus I L) :
    ‖exactFactor g r k t - factor g r k t‖ ≤ (t*intensity r)^2 := by
  have hm : ‖(t:ℂ)*symbol g r k‖ ≤ t*intensity r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (symbol_le g hr k) ht
  have hi : 0 ≤ intensity r := sum_nonneg fun _ _ => hr _
  rw [exactFactor,factor_form,show (t:ℂ)*(symbol g r k-intensity r) =
    ((-(intensity r)*t:ℝ):ℂ) + (t:ℂ)*symbol g r k by push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← sub_sub]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) ht))).trans
  exact (Complex.norm_exp_sub_one_sub_id_le (hm.trans hu)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hm 2)

variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

def loss (r : Dir I → ℝ) (u : B → ℝ) := ∑ b, (u b*intensity r)^2

theorem mesh_error (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, u b*intensity r ≤ 1) (k : Torus I L) :
    ‖exactFactor g r k Θ - ∏ b, factor g r k (u b)‖ ≤ loss r u := by
  have h : exactFactor g r k Θ = ∏ b, exactFactor g r k (u b) := by
    simp only [exactFactor,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [h]
  exact (contractions _ (fun b => exact_le g hr (hu b) k)
    (fun b => factor_le g hr k (hu b))).trans
      (sum_le_sum fun b _ => one_error g hr (hu b) (hl b) k)

end AH.Census.Group.Heat.Motion
