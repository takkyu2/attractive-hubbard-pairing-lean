module

public import Pairing.RoundRoot
public import Pairing.ShadeTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A per-trajectory cap for the three-dimensional observations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "t₀" => timed d u
local notation "s₀" => (fun b => before d (d b))
local notation "d₁" => Fintype.card I

variable {J : ℝ}

def rootCost (I : Type) [Fintype I] (a J : ℝ) :=
  (1+J)*scaleCost I*(48 / Real.sqrt a)

omit [NeZero L] in
theorem visits_nn : 0 ≤ visits g d u a p z w :=
  sum_nonneg fun _ _ => mul_nonneg (visitFee_nn _) (shade_nn g _ _ _)

omit [NeZero L] in
theorem visits_cap (h₃ : d₁ = 3) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (ht : Θ < n) (ha : 1 ≤ a) (hJ : 0 ≤ J) (hw : paced d u J w) :
    visits g d u a p z w ≤ rootCost I a J := by
  have h : 0 < a := zero_lt_one.trans_le ha
  apply le_trans _ (mul_le_mul_of_nonneg_left (root_series ha n)
    (mul_nonneg (by positivity : 0 ≤ 1+J) (scaleCost_pos I).le))
  rw [visits,← block_sum (d := d) hu ht,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hj : 0 < max a (j:ℝ) := h.trans_le (le_max_left ..)
  have hk := scaleCost_pos I
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (paid_block hd hw j) (by positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun b hb => ?_
  unfold visitFee
  split
  next he =>
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (last_nn _) (move_nn _))
    rw [← mul_div_assoc,mul_one]
    apply (shade_height g _ _ _).trans
    rw [h₃]
    exact div_le_div_of_nonneg_left hk.le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (max_le he (block_bounds hu hb).1)) _)
  rw [zero_mul]
  exact mul_nonneg (add_nonneg (last_nn _) (move_nn _)) (by positivity)

def listed (d : B → ℕ) (u : B → ℝ) (a J : ℝ) (p : I → ℝ) (z : X) (w : Word B I) :=
  if paced d u J w then visits g d u a p z w else 0

omit [NeZero L] in
theorem listed_nn : 0 ≤ listed g d u a J p z w := by
  unfold listed; split; exact visits_nn _; exact le_rfl

omit [NeZero L] in
theorem listed_cap (h₃ : d₁ = 3) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (ht : Θ < n) (ha : 1 ≤ a) (hJ : 0 ≤ J) :
    listed g d u a J p z w ≤ rootCost I a J := by
  unfold listed
  split
  next hw => exact visits_cap g h₃ hd hu ht ha hJ hw
  have h := scaleCost_pos I
  unfold rootCost; positivity

variable {V W : Type} (path : Word V I → Word W I → Word B I)
    (shift : Word V I → Word W I → X)

omit [NeZero L] in
theorem listed_signal (x : X) (m : Word V I) (n : Word W I) :
    listed g d u a J p (x+shift m n) (path m n) ≤
      signal g (fun b => max a (t₀ b)) (fun b m n => visitFee d u a (path m n) b)
        (fun b m n => shift m n + walked δ (s₀ b) (path m n)) p x m n := by
  apply le_trans (show listed g d u a J p (x+shift m n) (path m n) ≤
      visits g d u a p (x+shift m n) (path m n) by
    unfold listed; split; exact le_rfl; exact visits_nn _)
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  dsimp only
  by_cases he : a ≤ t₀ b
  · rw [max_eq_right he,add_assoc]
  simp only [visitFee,ite_eq_right he,zero_mul]

end AH.Census.Group.Heat.Motion
