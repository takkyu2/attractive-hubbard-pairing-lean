module

public import Pairing.SlabMeasure
public import Pairing.SlabDomination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unobserved time length drops out of the comparison -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {n : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) (S : Finset (Coord n)) (δ : I → X)
  {a b l u k : ℝ} (i : Coord n)

theorem time_change (z : State J n) (ha : 0 < a) (hb : 0 < b) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : dt (side n)*a*Fintype.card J ≤ l-1) (hk : 0 ≤ k)
    (f : Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hf : ∑ R, f R ^ 2 * clocks S a z R ≤ (v * boost S a k z)^2) :
    (∑ R, f R * ∏ i, ticket e S δ (z (i-1)) (z i) a b l (dt (side n)) i (R i)) ≤
      v * ∏ i, atTime e S δ a b l (dt (side n)) k i (z (i-1)) (z i) := by
  have hu : 0 < dt (side n) := by unfold dt side; positivity
  simp only [atTime_eq,prod_mul_distrib,← mul_assoc]
  exact square_product (fun i => weightAt S (z (i-1)) a (dt (side n)) i)
    (fun i => ticket e S δ (z (i-1)) (z i) a b l (dt (side n)) i)
    (fun i => billAt e S δ (z (i-1)) (z i) a b l (dt (side n)) i)
    (fun i => weightAt_nn S _ i ha.le hu.le)
    (fun i => ticket_ac e S δ _ _ i b l ha hu)
    (fun i => ticket_bill e S δ _ _ i b ha hu hl hl' hx)
    (fun i => billAt_nn e S δ _ _ i ha hb hu hl hl' hx) f
    (mul_nonneg hv (boost_nn S _ a hk)) hf

def idleCost (J : Type) [Fintype J] (i : Coord n) : ℝ :=
  if rim S i then 4*Fintype.card (Fock J) else 1

theorem pause_sq (J : Type) [Fintype J] :
    Squares (idleCost S J i) (Matrix.of (fun z w : Fock J => pause S z w i)) := by
  have hp : 0 < idleCost S J i := by unfold idleCost; split <;> positivity
  apply RowTest.squares (h := fun _ => 1) _ _ (fun _ => zero_lt_one) hp
  · refine ⟨hp.le,fun _ _ => pause_nn ..,fun z => ?_⟩
    by_cases hi : rim S i
    · simp [pause,hi,idleCost,mul_comm]
    simp [pause,hi,idleCost]
  ext z w
  by_cases h : z = w
  · simp [h]
  simp [pause,h,Ne.symm h]

def schedule (J : Type) [Fintype J] (d : ℝ) (i : Coord n) :=
  if i ∈ S then Real.exp (dt (side n) * d) else idleCost S J i

theorem schedule_prod (J : Type) [Fintype J] (d : ℝ) :
    ∏ i, schedule S J d i =
      Real.exp (S.card*(dt (side n)*d)) * (4*Fintype.card (Fock J))^(border S).card := by
  have he (i) : schedule S J d i = (if i ∈ S then Real.exp (dt (side n)*d) else 1) *
      (if rim S i then (4:ℝ)*Fintype.card (Fock J) else 1) := by
    by_cases hi : i ∈ S <;> simp [schedule,idleCost,rim,hi]
  simp only [he,prod_mul_distrib,prod_ite_mem,univ_inter,← prod_filter,prod_const,
    Real.exp_nat_mul,border,mul_pow]

variable [Nonempty I]

theorem time_sum (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b-1) (hk : 0 < k)
    (hr : ratio a b k (Fintype.card I) ≤ 1) :
    (∑ z : State J n, ∏ i, atTime e S δ a b (slack a b) (dt (side n)) k i (z (i-1)) (z i)) ≤
      Fintype.card (Fock J) * (Real.exp (S.card*(dt (side n)*
      expense a b k (Fintype.card I) (Fintype.card J))) * (4*Fintype.card (Fock J))^(border S).card) := by
  rw [← schedule_prod]
  apply squares_circle
  · intro j; unfold schedule idleCost; split_ifs <;> positivity
  intro j
  rw [schedule,atTime]
  split
  · exact balanced_sq e δ ha hb hc (by unfold dt; positivity) hx hk hr
  exact pause_sq S j J

end AH.Census
