module

public import Pairing.GroupExponent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Symmetric transfer bound with separate fields in each region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [Fintype I]
  [AddCommGroup X] (e : J ↪ X) (δ : I → X) (F : J → C)
  (a b g u : ℝ) (k : C → ℝ)

def factor (z w : Fock J) :=
  (half z a u * half w a u) * charge F z w g k

def inside : Op J :=
  Matrix.of fun z w => factor F a g u k z w * bill e δ z w a b (slack a b) u

theorem inside_symm : (inside e δ F a b g u k).IsSymm := by
  ext z w
  simp only [inside,transpose_apply,of_apply,factor]
  rw [mul_comm (half w a u),charge_rev F w z,bill_symm e δ w z]

variable [Nonempty I] {F k a b g u} {M : ℕ}

theorem inside_sq (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a) (hu : 0 ≤ u)
    (hx : u*a*Fintype.card J ≤ slack a b - 1) (hk : ∀ c, 0 < k c)
    (he : g = gain a b (Fintype.card I) M) :
    Squares (Real.exp (u*(effort (I := I) F k M*(b^2/a)))) (inside e δ F a b g u k) := by
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0 < g := by rw [he,gain]; positivity
  let v (z : Fock J) := weight F z g k / half z a u
  have hv (z) : 0 < v z := div_pos (weight_pos F z hg hk) (Real.exp_pos _)
  apply RowTest.squares _ (inside_symm ..) hv (Real.exp_pos _)
  refine ⟨(Real.exp_pos _).le,fun z w => mul_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (charge_pos F z w hg hk).le)
    (bill_nn e δ z w ha.le hb.le hu (slack_gt ha hb).le (slack_le hb hc) hx),?_⟩
  intro z
  unfold v
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < half z a u from Real.exp_pos _),Finset.sum_mul]
  have ht := mul_le_mul_of_nonneg_left (bill_row e δ z hF hw hm ha hb hu hk he) (sq_nonneg (half z a u))
  have hh : (half z a u)^2 = Real.exp (u*a*(odd z).card/4) := by
    rw [half,pow_two,← Real.exp_add]
    congr 1; ring
  conv_rhs at ht => rw [hh,← mul_assoc,← Real.exp_add,add_comm (_/4),sub_add_cancel]
  apply le_trans _ ht
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun w _ => by
    rw [inside,of_apply,factor]
    have hw' : 0 < half w a u := Real.exp_pos _
    field_simp)

end AH.Census.Group
