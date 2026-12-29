module

public import Pairing.WatchTime
public import Pairing.WatchPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A logarithmic cap per trajectory in two dimensions -/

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

theorem log_increment {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hs : b ≤ t) :
    b/t ≤ 2*(Real.log (t+b) - Real.log t) := by
  have h : 0 < t+b := by positivity
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < t/(t+b))
  rw [Real.log_div ht.ne' h.ne'] at he
  have hh : b/t ≤ 2*(1-t/(t+b)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hs hb]
  linarith only [he,hh]

theorem log_cap (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (hm : ∀ b, u b ≤ 1)
    (ha : 1 ≤ a) :
    ∑ b, due d u a b / t₀ b ≤ 2*(Real.log (max a Θ) - Real.log a) := by
  let f t := Real.log (max a t)
  have h : 0 < a := zero_lt_one.trans_le ha
  rw [show Real.log (max a Θ) - Real.log a = f Θ - f 0 by simp only [f,max_eq_left h.le],
    ← time_telescope hd,Finset.mul_sum]
  apply sum_le_sum
  intro b _
  unfold due
  split
  next hb =>
    change _ ≤ 2 * (Real.log (max a (t₀ b + u b)) - Real.log (max a (t₀ b)))
    rw [max_eq_right (hb.trans (le_add_of_nonneg_right (hu _))),max_eq_right hb]
    exact log_increment (h.trans_le hb) (hu b) ((hm b).trans (ha.trans hb))
  rw [zero_div]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log
    (h.trans_le (le_max_left ..)) (max_le_max_left _ (le_add_of_nonneg_right (hu b)))))

end AH.Census.Group.Heat.Motion
