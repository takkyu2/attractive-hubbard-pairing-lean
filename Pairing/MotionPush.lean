module

public import Pairing.MotionBoost
public import Pairing.StopEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Directed exponential moments centred at the nominal drift -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}

variable {ξ : I → ℝ}

omit [Fintype I] in
theorem drift_half (hp : ∀ i, |p i| ≤ 1/2) (j) : 1/2 ≤ drift p j := by
  linarith only [(drift_range hp j).1]

omit [Fintype I] in
theorem drift_nn (hp : ∀ i, |p i| ≤ 1/2) (j) : 0 ≤ drift p j :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans (drift_half hp j)

omit [Fintype I] in
theorem offset_bound (h : ∀ i, |ξ i| ≤ q) (j : Dir I) : |AH.offset ξ j| ≤ q := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [AH.offset,h]

def ceiling (p ξ : I → ℝ) := ∑ i, (2 * p i * ξ i + 2 * (ξ i)^2)

theorem push_le (hp : ∀ i, |p i| ≤ 1/2) (hξ : ∀ i, |ξ i| ≤ 1) :
    gain (drift p) (AH.offset ξ) ≤ ceiling p ξ := by
  apply (gain_le (drift_nn hp) (offset_bound hξ)).trans_eq
  rw [Fintype.sum_prod_type,ceiling]
  exact sum_congr rfl fun i _ => by
    rw [Fintype.sum_bool]
    simp only [drift,AH.offset,Bool.false_eq_true,↓reduceIte]
    ring

variable [Fintype B] {u : B → ℝ}

def countAt (I : Type) (i : I) (q : ℝ) (j : I) := if j = i then q else 0

theorem count_bound (I : Type) (i : I) (h : |t| ≤ q) (j : I) : |countAt I i t j| ≤ q := by
  by_cases he : j = i
  · simpa [countAt,he] using h
  simpa [countAt,he] using (abs_nonneg _).trans h

theorem ceiling_count (i : I) (p : I → ℝ) (q : ℝ) :
    ceiling p (countAt I i q) = 2*p i*q + 2*q^2 := by
  rw [ceiling,sum_eq_single_of_mem i (mem_univ _)]
  · simp [countAt]
  intro j _ hj
  simp [countAt,hj]

def read (u : B → ℝ) (i : I) (p : I → ℝ) (q : ℝ) (b : B) (v : Option (Dir I)) :=
  direction (countAt I i q) v - u b * (2*p i*q + 2*q^2)

omit [Fintype B] in
theorem read_sub (hp : ∀ i, |p i| ≤ 1/2) (hq : |q| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (i : I) (b : B) :
    ∑ v, draw (drift p) u b v * Real.exp (read u i p q b v) ≤ 1 := by
  have he := push_le hp (count_bound I i hq)
  rw [ceiling_count] at he
  exact compensated (drift_nn hp) (hu b) he

end AH.Census.Group.Heat.Motion
