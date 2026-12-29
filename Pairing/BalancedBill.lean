module

public import Pairing.ClockComparison
public import Pairing.QuadraticRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Symmetric allocation of the unmatched occupation tilt at the two cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) (z w : Fock J) (a b l u k : ℝ)

omit [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I] in
theorem agrees_rev (s : Bool) (x y : X) : agrees e z w s x y ↔ agrees e w z s y x := by
  unfold agrees
  apply forall_congr'
  intro j
  rw [← neg_sub (totalAt z j),← neg_sub (Wire.pin (e j) x),← neg_sub (diffAt z j),
    mul_neg,neg_inj,neg_inj]

theorem moves_rev : moves e δ z w = moves e δ w z := by
  unfold moves
  conv_lhs => rw [← sum_rev]
  simp only [allowed,dst_rev,src_rev,agrees_rev e z w,ne_comm (a := z)]

theorem bill_symm : bill e δ z w a b l u = bill e δ w z a b l u := by
  by_cases he : z = w
  · rw [he]
  simp [bill,he,Ne.symm he,moves_rev e δ z w]

def half := Real.exp (u*a*(odd z).card/8)

def balanced : Op J :=
  Matrix.of fun z w => half z a u * half w a u * bill e δ z w a (k*b) l u

theorem balanced_symm : (balanced e δ a b l u k).IsSymm := by
  ext z w
  simp only [balanced,transpose_apply,of_apply]
  rw [mul_comm (half w a u),bill_symm]

variable [Nonempty I] {a b u k}

theorem balanced_sq (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a) (hu : 0 ≤ u)
    (hx : u*a*Fintype.card J ≤ slack a b - 1) (hk : 0 < k)
    (hr : ratio a b k (Fintype.card I) ≤ 1) :
    Squares (Real.exp (u*expense a b k (Fintype.card I) (Fintype.card J)))
      (balanced e δ a b (slack a b) u k) := by
  let r := ratio a b k (Fintype.card I)
  let v (z : Fock J) := shieldWeight e δ z r / half z a u
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hv (z : Fock J) : 0 < v z := by unfold v shieldWeight r ratio half; positivity
  apply RowTest.squares _ (balanced_symm ..) hv (Real.exp_pos _)
  refine ⟨(Real.exp_pos _).le,fun z w => mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (bill_nn e δ z w ha.le (mul_pos hk hb).le hu (slack_gt ha hb).le (slack_le hb hc) hx),?_⟩
  intro z
  unfold v
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < half z a u from Real.exp_pos _),Finset.sum_mul]
  have ht := tilted_row e δ z ha hb hu hk (r := r) rfl hr
  apply le_trans _ ht
  exact le_of_eq (sum_congr rfl fun w _ => by
    rw [balanced,of_apply,cost,show Real.exp (u*a*(odd z).card/4) = (half z a u)^2 by
      rw [half,pow_two,← Real.exp_add]; congr 1; ring]
    have he : 0 < half w a u := Real.exp_pos _
    field_simp)

end AH.Census
