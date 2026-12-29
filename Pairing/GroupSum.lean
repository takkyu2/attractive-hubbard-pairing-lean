module

public import Pairing.GroupProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchange-scale bound with a separate clock probe in every region at every step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [Fintype I]
  [AddCommGroup X] [Nonempty I] (e : J ↪ X) (δ : I → X) (F : J → C)
  {n : ℕ} (S : Finset (Coord n)) (k : Coord n → C → ℝ) (M : ℕ)

def toll (τ : ℝ) (i : Coord n) :=
  schedule S J (effort (I := I) F (k i) M * τ) i

omit [Nonempty I] [Fintype C] in
theorem toll_prod (τ : ℝ) :
    (Fintype.card (Fock J):ℝ) * ∏ i, toll (I := I) F S k M τ i = totalCost (I := I) F S k M τ := by
  have h (i : Coord n) : toll (I := I) F S k M τ i =
      (if i ∈ S then Real.exp (dt (side n)*(effort (I := I) F (k i) M * τ)) else 1) *
      (if rim S i then (4:ℝ)*Fintype.card (Fock J) else 1) := by
    by_cases hi : i ∈ S <;> simp [toll,schedule,idleCost,rim,hi]
  simp only [h,prod_mul_distrib,prod_ite_mem,univ_inter,← prod_filter,prod_const,
    ← Real.exp_sum,border,mul_pow,totalCost,Finset.sum_mul,Finset.mul_sum]

variable {F k M} {a b g : ℝ}

theorem tilted_sum (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b - 1) (hk : ∀ i c, 0 < k i c)
    (he : g = gain a b (Fintype.card I) M) :
    (∑ z : State J n, ∏ i, edge e δ F S a b g k i (z (i-1)) (z i)) ≤
      totalCost (I := I) F S k M (b^2/a) := by
  rw [← toll_prod]
  apply squares_circle
  · intro i; unfold toll schedule idleCost; split_ifs <;> positivity
  intro i
  rw [toll,schedule,edge]
  split
  · exact inside_sq e δ hF hw hm ha hb hc (by unfold dt; positivity) hx (hk i) he
  exact pause_sq S i J

theorem local_count (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b - 1) (hk : ∀ i c, 0 < k i c)
    (he : g = gain a b (Fintype.card I) M)
    (f : Tape n J → ℝ) (A : State J n → Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hfg : ∀ z R, legal e δ S z R → f R ≤ A z R)
    (htest : ∀ z, ∑ R, A z R ^ 2 * clocks S a z R ≤ (v * test F S a g k z)^2) :
    census e S δ a b (slack a b) f ≤ v * totalCost (I := I) F S k M (b^2/a) := by
  have hg : 0 < g := by rw [he,gain]; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (tilted_sum e δ S hF hw hm ha hb hc hx hk he) hv)
  rw [census,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  apply le_trans _ (local_change e δ S z ha hb hc hx hg hk (A z) hv (htest z))
  apply sum_le_sum
  intro R _
  have hn : 0 ≤ ∏ j, ticket e S δ (z (j-1)) (z j) a b (slack a b)
      (dt (side n)) j (R j) := prod_nonneg fun _ _ => ticket_nn _ _ _ _ _ ha.le hb.le
        (zero_le_one.trans (slack_gt ha hb).le) (by unfold dt; positivity) _ _
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hfg z R (supported e δ S hz.ne')) hz.le

end AH.Census.Group
