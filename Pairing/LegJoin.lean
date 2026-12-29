module

public import Pairing.LegMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Gluing estimates for an ordinary line and a line broken at two fixed probes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral

variable {X : Type} {P Q P' Q' : X → X → ℝ} {x y z w : X} {b c t s : ℝ}

structure Smooth (P : X → X → ℝ) (b : ℝ) : Prop where
  nn : ∀ x y, (0:ℝ) ≤ P x y
  low : 0 ≤ b
  cap : ∀ x y, P x y ≤ b

def broken (P Q : X → X → ℝ) (x y z w : X) := P x z * Q w y

theorem broken_floor (ht : 0 ≤ t) (hp : t ≤ P x z) (hq : t ≤ Q w y) :
    t^2 ≤ broken P Q x y z w := by
  rw [sq]
  exact mul_le_mul hp hq ht (ht.trans hp)

theorem broken_cap (hp : Smooth P b) (hq : Smooth Q b) : broken P Q x y z w ≤ b^2 := by
  rw [sq]
  exact mul_le_mul (hp.cap ..) (hq.cap ..) (hq.nn ..) hp.low

theorem cut_cost (hp : Smooth P b) (hq : Smooth Q b)
    (hp' : 0 ≤ P' x z) (hq' : 0 ≤ Q' w y)
    (ht₀ : 0 ≤ t) (hs₀ : 0 ≤ s)
    (ht : P x z - P' x z ≤ t) (hs : Q w y - Q' w y ≤ s) :
    broken P Q x y z w - broken P' Q' x y z w ≤ t * Q w y + P x z * s := by
  unfold broken
  have ep := hp.nn x z
  have eq := hq.nn w y
  by_cases h : P x z ≤ P' x z
  · have h₀ := mul_le_mul_of_nonneg_right h hq'
    nlinarith only [h₀,mul_le_mul_of_nonneg_left hs ep,mul_nonneg ht₀ eq]
  have hh := not_le.mp h
  nlinarith only [mul_le_mul_of_nonneg_right ht eq,mul_le_mul_of_nonneg_left hs hp',
    mul_le_mul_of_nonneg_right hh.le hs₀]

theorem broken_cost (hp : Smooth P b) (hq : Smooth Q b)
    (hp' : Smooth P' b) (hq' : Smooth Q' b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hp₁ : P x z - P' x z ≤ t) (hq₁ : Q w y - Q' w y ≤ s) :
    broken P Q x y z w - broken P' Q' x y z w ≤ (t+s)*b :=
  (cut_cost hp hq (hp'.nn ..) (hq'.nn ..) ht hs hp₁ hq₁).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hq.cap ..) ht)
      (mul_le_mul_of_nonneg_right (hp.cap ..) hs)).trans_eq (by ring))

variable [Fintype X]

structure SubKernel (P : X → X → ℝ) (b : ℝ) : Prop extends Smooth P b where
  left : ∀ x, ∑ z, P x z ≤ 1
  right : ∀ y, ∑ z, P z y ≤ 1

def joined (P Q : X → X → ℝ) (x y : X) := ∑ z, broken P Q x y z z

theorem joined_cap (hp : SubKernel P b) (hq : Smooth Q b) :
    joined P Q x y ≤ b := by
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hq.cap z y) (hp.nn x z)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hp.low (hp.left x)

theorem joined_floor (hp : Smooth P b) (hq : Smooth Q b) (ht : 0 ≤ t)
    (W : Finset X) (hw : ∀ z ∈ W, t ≤ P x z ∧ t ≤ Q z y) :
    W.card * t^2 ≤ joined P Q x y := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun z hz => broken_floor ht (hw z hz).1 (hw z hz).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ =>
      mul_nonneg (hp.nn ..) (hq.nn ..))

theorem joined_cost (hp : SubKernel P b) (hq : SubKernel Q b)
    (hp' : Smooth P' b) (hq' : Smooth Q' b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (W : Finset X) (hw : ∀ z ∉ W, P x z - P' x z ≤ t ∧ Q z y - Q' z y ≤ s) :
    joined P Q x y - joined P' Q' x y ≤ W.card*b^2 + (t+s) := by
  rw [joined,joined,← sum_sub_distrib]
  refine (sum_le_sum (g := fun z => (if z ∈ W then b^2 else 0) +
    (t * Q z y + P x z * s)) ?_).trans ?_
  · intro z _
    by_cases hz : z ∈ W
    · rw [ite_eq_left hz]
      exact (sub_le_self _ (mul_nonneg (hp'.nn ..) (hq'.nn ..))).trans
        ((broken_cap hp.toSmooth hq.toSmooth).trans
          (le_add_of_nonneg_right (add_nonneg (mul_nonneg ht (hq.nn ..)) (mul_nonneg (hp.nn ..) hs))))
    rw [ite_eq_right hz,zero_add]
    exact cut_cost hp.toSmooth hq.toSmooth (hp'.nn ..) (hq'.nn ..) ht hs
      (hw z hz).1 (hw z hz).2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  refine add_le_add ?_ (add_le_add (mul_le_of_le_one_right ht (hq.right y))
    (mul_le_of_le_one_left hs (hp.left x)))
  rw [← sum_filter,show univ.filter (· ∈ W) = W by ext; simp,sum_const,nsmul_eq_mul]

end AH.Census.Group.Heat.Motion
