module

public import Pairing.GroupPrices
public import Pairing.Crowding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A large counting field for jumps between two unpaired local states -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group

def gain (a b d M : ℝ) := a/(128*d*M*b)
def unitCost (d M j Q : ℝ) := 4*j + 4096*d^2*M*Q

theorem identity {a b d M : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : 0 < M)
    (j q Q u : ℝ) (g : ℝ) (he : g = gain a b d M) :
    (1 + 4*(slack a b-1)*(u*a*j)-u*a*q/2) +
      4*u*b*(8*d*(Q/g + M*q*g)) = u*(unitCost d M j Q*(b^2/a)) - u*a*q/4 + 1 := by
  subst g
  unfold slack unitCost gain
  field_simp
  ring

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [Fintype I]
  [AddCommGroup X] [Nonempty I] (e : J ↪ X) (δ : I → X)
  (F : J → C) (z : Fock J) (k : C → ℝ) (M : ℕ)

def effort := unitCost (Fintype.card I) M (Fintype.card J) (∑ j, (k (F j))^2)

variable {F M k} {a b g u : ℝ}

theorem bill_row (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hk : ∀ c, 0 < k c)
    (he : g = gain a b (Fintype.card I) M) :
    ∑ w, bill e δ z w a b (slack a b) u * (charge F z w g k * weight F w g k) ≤
    Real.exp (u*(effort (I := I) F k M*(b^2/a)) - u*a*(odd z).card/4) * weight F z g k := by
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm' : 0 < (M:ℝ) := by positivity
  have hg : 0 < g := by rw [he,gain]; positivity
  have hz := (weight_pos F z hg hk).le
  have hj := (row_jump e δ z hg hk hF).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bill_sum F z hw hg k) (by positivity)) hz)
  simp only [bill,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    charge_self,one_mul,mul_assoc (4*u*b),← Finset.mul_sum]
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*u*b by positivity)))
  rw [← mul_assoc (4*u*b),← add_mul,base,identity ha hb hd hm' _ _ _ _ _ he]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hz

end AH.Census.Group
