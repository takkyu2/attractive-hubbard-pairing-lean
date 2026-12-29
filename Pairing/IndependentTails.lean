module

public import Pairing.PairClock
public import Pairing.Collision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous exceptional sets for disjoint two-site clock records -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [DecidableEq J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : (J × Bool) ↪ X) (i : I) {δ : I → X} {t U μ β ε : ℝ}
  {n m : ℕ} (s : Fin m ↪ Coord n)

def joint_test (F : J → Renewal.Bits m → ℝ) (R : Tape n (J × Bool)) :=
  ∏ j, F j (pattern s R j)

theorem joint_two (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hcold : 2048*(Fintype.card I:ℝ)^2*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n L m : ℕ) (s : Fin m ↪ Coord n) (F : J → Renewal.Bits m → ℝ) (q : ℝ),
      N = side n → side n = L+L → 0 ≤ q → (∀ j y, 0 ≤ F j y) → (∀ j y, F j y ≤ 1) →
      (∀ j, Renewal.E (Renewal.hit (dt N*(β*U/2))) (F j) ≤ q) →
      sample e (bin s) δ t U μ β i (joint_test s F) ≤ (2*Z δ t U μ β) *
        (Real.sqrt (2*q^Fintype.card J) * tax (bin s) (J × Bool) 1
          (β*scale t U) (Fintype.card I)) + ε := by
  have ha : 0 ≤ β*U/2 := by positivity
  have ht' : 2048*(Fintype.card I:ℝ)^2*1*t ≤ U := by simpa using hcold
  filter_upwards [comparison_windows e i hs ht hU hμ hβ le_rfl ht' hε,
    Renewal.eventual_multiplier J ha] with N h he n L m s F q hn hm hq hf hf' hg
  subst N
  have h₀ (R) : 0 ≤ joint_test s F R := prod_nonneg fun j _ => hf _ _
  have h₁ (R) : joint_test s F R ≤ 1 := by
    apply le_trans (prod_le_prod₀ (s := univ) (f := fun j => F j (pattern s R j)) (g := fun _ => 1)
      (fun _ _ => hf _ _) (fun _ _ => hf' _ _))
    exact le_of_eq prod_const_one
  apply h n L _ _ _ rfl hm (by positivity) h₀ h₁
  intro z
  apply le_trans (b := ∑ R, joint_test s F R * clocks (bin s) (β*U/2) z R)
  · exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_right
      (by rw [pow_two]; exact mul_le_of_le_one_right (h₀ R) (h₁ R))
      (prod_nonneg fun _ _ => weightAt_nn _ _ _ ha (by unfold dt; positivity) _)
  apply le_trans (joint_reference s z ha F hf)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (boost_ge _ _ ha le_rfl)))
  have hh : m ≤ side n := by simpa [Coord] using Fintype.card_le_of_injective s s.injective
  have hu : 0 ≤ dt (side n)*(β*U/2) := by unfold dt; positivity
  have hh' : 0 ≤ Renewal.hit (dt (side n)*(β*U/2)) := by unfold Renewal.hit; positivity
  have hp j : 0 ≤ Renewal.E (Renewal.hit (dt (side n)*(β*U/2))) (F j) :=
    sum_nonneg fun x _ => mul_nonneg (Renewal.w_nn _ _ hh' (Renewal.hit_le hu)) (hf _ _)
  apply mul_le_mul (he m hh) _ (prod_nonneg (fun j _ => hp j)) (by norm_num)
  simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
    (fun j _ => hp j) (fun j _ => hg j)

end AH.Census
