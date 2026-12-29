module

public import Pairing.GridMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Controlling small determinants before taking the mesh limit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

theorem pin_mass_bound (X : Type) [Fintype X] {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ n in atTop, (∑ R : Record X n, |mass U β R|) ≤ Real.exp (β*U/2 * Fintype.card X) := by
  filter_upwards [mass_nonneg X hU.le hβ.le,eventually_gt_atTop 0] with n hn hn'
  simp_rw [fun R => abs_of_nonneg (hn R),mass,Records.weight]
  rw [← Fintype.prod_sum,prod_const,card_univ,Fintype.card_fin]
  let a := β*U/2 * Fintype.card X
  have hu : 0 ≤ dt n := by unfold dt; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have he : ∑ p : Option (X × Bool), rates (β*U/2) a (dt n) p = dt n * a + 1 := by
    rw [Fintype.sum_option]
    simp only [rates,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat]
    unfold a
    ring
  rw [he]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans_eq ?_
  rw [← Real.exp_nat_mul,dt,mul_inv_cancel_left₀ (by positivity)]

def thinMass (δ : I → X) (t U μ β : ℝ) (i : I) (q : ℝ) (n : ℕ) :=
  ∑ R : Record X n, if |(spacetime δ t U μ β i R).det| < q then probMass δ t U μ β i R else 0

theorem thin (δ : I → X) (t μ : ℝ) (i : I) (hU : 0 < U) (hβ : 0 < β) {ε : ℝ}
    (hε : 0 < ε) : ∃ q > 0, ∀ᶠ n in atTop, thinMass δ t U μ β i q n ≤ ε := by
  let B := Real.exp (β*U/2 * Fintype.card X)
  have hb : 0 < B := Real.exp_pos _
  let q := Real.sqrt (ε/B)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,hq,?_⟩
  filter_upwards [pin_mass_bound X hU hβ] with n h
  calc
    _ ≤ ∑ R : Record X n, |mass U β R| * q^2 := by
      apply sum_le_sum
      intro R _
      split
      · rename_i hh
        rw [probMass,←grid_value,←sq_abs (spacetime δ t U μ β i R).det]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh.le _) (abs_nonneg _)
      positivity
    _ ≤ B * q^2 := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ε := by unfold q; rw [Real.sq_sqrt (div_nonneg hε.le hb.le),mul_div_cancel₀ _ hb.ne']

end AH.Sweep
