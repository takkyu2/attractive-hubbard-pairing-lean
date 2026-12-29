module

public import Pairing.Legible
public import Pairing.ClockScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Paying for all electronic degrees of freedom in a fixed exchange band -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group

variable {J C : Type} [Fintype C] [Fintype J] {F : J → C} {M : ℕ}
  {d E r q : ℝ} {n : ℕ} {S : Finset (Coord n)}

def regionPrice (M : ℕ) (d E : ℝ) :=
  Real.exp (M*(3*Real.log 4 + (4+4096*d^2*M)*E))

theorem width.total (hw : width F M) :
    (Fintype.card J:ℝ) ≤ Fintype.card C * (M:ℝ) := by
  have h₁ : (∑ c, ∑ j : J, if F j = c then 1 else (0:ℕ)) ≤ ∑ _ : C, M :=
    sum_le_sum fun c _ => by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]; exact hw c
  rw [sum_comm] at h₁
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,mul_one] at h₁
  exact_mod_cast h₁

theorem price (hw : width F M) (hc : (border S).card ≤ 2) (hE : 0 ≤ E) (d : ℝ) :
    ceilingCost S E d M J ≤ 16 * regionPrice M d E ^ Fintype.card C := by
  have hb : 1 ≤ (4:ℝ) * dimension J := by
    rw [state_size]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  unfold ceilingCost
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb hc) (Real.exp_pos _).le) (Nat.cast_nonneg (Fintype.card (Fock J)))).trans
  change dimension J * (Real.exp (unitCost d M (Fintype.card J) (Fintype.card J)*E) *
    (4*dimension J)^2) ≤ _
  have he : dimension J = Real.exp (Fintype.card J * Real.log 4) := by
    rw [state_size,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he,regionPrice,← Real.exp_nat_mul]
  generalize h : (Fintype.card J:ℝ) = j
  have h₁ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h₂ := hw.total
  rw [h] at h₂
  have h₃ : j*(3*Real.log 4+(4+4096*d^2*M)*E) ≤
      Fintype.card C * (M*(3*Real.log 4 + (4+4096*d^2*M)*E)) := by
    rw [← mul_assoc (Fintype.card C:ℝ)]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by norm_num))
  rw [show j*(3*Real.log 4+(4+4096*d^2*M)*E) =
    3*(j*Real.log 4)+unitCost d M j j*E by unfold unitCost; ring,
    Real.exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  exact le_of_eq (by ring)

theorem small_price (hw : width F M) (hc : (border S).card ≤ 2) (hE : 0 ≤ E)
    (hr : 0 < r) (hq : regionPrice M d E ≤ r*q) :
    r⁻¹ ^ Fintype.card C * ceilingCost S E d M J ≤ 16 * q ^ Fintype.card C := by
  have h₁ : r⁻¹ * regionPrice M d E ≤ q := (inv_mul_le_iff₀ hr).mpr hq
  refine (mul_le_mul_of_nonneg_left (price hw hc hE d) (by positivity)).trans ?_
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold regionPrice; positivity) h₁ _) (by norm_num)

end AH.Census.Group
