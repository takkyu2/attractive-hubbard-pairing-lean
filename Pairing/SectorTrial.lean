module

public import Pairing.SectorProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local clock tests with arbitrary dependence within each region -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] (F : J → C) (c : C)
  {n : ℕ} (S : Finset (Coord n)) {x a : ℝ} (z : State J n)

def recordOf (R : Tape n J) (c : C) (i : Coord n) := selectMark F c (R i)

def trialLaw (x : ℝ) (R : Tape n J) :=
  ∏ i, unit F c (z (i-1)) (rate S x i) (R i)

theorem trial_nn (hx : 0 ≤ x) (R : Tape n J) : 0 ≤ trialLaw F c S z x R :=
  prod_nonneg fun i _ => unit_nn F c _ (rate_nn S hx i) _

theorem trial_one (hx : 0 ≤ x) : ∑ R, trialLaw F c S z x R = 1 := by
  unfold trialLaw
  rw [← Fintype.prod_sum]
  simp only [unit_one _ _ _ (rate_nn S hx _),prod_const_one]

omit [Fintype J] in
theorem inject : Function.Injective (recordOf (n := n) F) := by
  intro R T h
  funext i
  exact preserves F (funext fun c => congrFun (congrFun h c) i)

variable [Fintype C]

theorem regional_ratio (ha : 0 ≤ a) (R : Tape n J) :
    clocks S a z R =
      (∏ i, ratioRate F (rate S (dt (side n)*a) i)) *
      ∏ c, trialLaw F c S z (dt (side n)*a) (recordOf F R c) := by
  unfold clocks trialLaw recordOf
  simp_rw [divide F S _ a (dt (side n)) _ _ (by unfold dt; positivity)]
  rw [prod_mul_distrib,prod_comm (s := (univ : Finset (Coord n))) (t := (univ : Finset C))]

theorem separate (ha : 0 ≤ a)
    (hc : (∏ i, ratioRate F (rate S (dt (side n)*a) i)) ≤ 2)
    (f : C → Tape n J → ℝ) (hf : ∀ c R, 0 ≤ f c R) :
    ∑ R, (∏ c, f c (recordOf F R c)) * clocks S a z R ≤
      2 * ∏ c, ∑ Y, f c Y * trialLaw F c S z (dt (side n)*a) Y := by
  have hx : 0 ≤ dt (side n)*a := by unfold dt; positivity
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image (recordOf (n := n) F))) ?_)
  · rw [sum_image (inject F).injOn]
    apply sum_le_sum
    intro R _
    rw [regional_ratio F S z ha,mul_left_comm,prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (prod_nonneg fun _ _ => hf ..)
      (prod_nonneg fun _ _ => trial_nn _ _ _ _ hx _))
  intro Y _ _
  exact mul_nonneg (by norm_num) (prod_nonneg fun _ _ =>
    mul_nonneg (hf ..) (trial_nn _ _ _ _ hx _))

end AH.Census.Group
