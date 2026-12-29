module

public import Pairing.MotionIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jump counts on arbitrary subintervals with a free margin at a prescribed endpoint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

open Stopping

variable {S : Finset B} {J : ℝ}

def jumps (S : Finset B) (w : Word B I) := (S.filter fun b => w b ≠ none).card

def meter (I : Type) [Fintype I] (u : B → ℝ) (b : B) (v : Option (Dir I)) :=
  score (fun _ => 1) v - u b * (4*(Fintype.card I:ℝ))

omit [Fintype B] in
theorem meter_le (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (b : B) :
    ∑ v, draw (drift p) u b v * Real.exp (meter I u b v) ≤ 1 := by
  apply compensated (drift_nn hp) (hu b)
  apply (gain_le (F := fun _ => 1) (drift_nn hp) (by intro; norm_num)).trans_eq
  rw [← Finset.sum_mul,← intensity,drift_total]
  ring

omit [Fintype B] in
theorem meter_sum (u : B → ℝ) (S : Finset B) (w : Word B I) :
    ∑ b ∈ S, meter I u b (w b) = (jumps S w:ℝ) - 4*d₀*elapsed u S := by
  have he (v : Option (Dir I)) : score (fun _ => 1) v = (if v ≠ none then 1 else 0) := by
    cases v <;> simp [score]
  simp only [meter,he,sum_sub_distrib,← Finset.sum_mul,← sum_filter,sum_const,nsmul_eq_mul,
    one_mul,elapsed,jumps,mul_comm]

omit [Fintype B] in
theorem singleton_order (S : Finset B) : Ordered ({S} : Finset (Finset B)) := by
  intro A hA B hB
  rw [mem_singleton.mp hA,mem_singleton.mp hB]
  exact .inl (Subset.refl _)

omit [Fintype B] in
theorem meter_cross {w : Word B I} (h : J ≤ jumps S w) (u : B → ℝ) :
    ∃ A ∈ ({S} : Finset (Finset B)), crosses (meter I u) (J-4*d₀*elapsed u S) A w :=
  ⟨S,mem_singleton_self _,by rw [crosses,meter_sum]; exact sub_le_sub h le_rfl⟩

theorem many_jumps (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (S : Finset B) (J : ℝ) :
    restricted (drift p) u (fun w => J ≤ jumps S w) ≤ Real.exp (-(J-4*d₀*elapsed u S)) :=
  maximal none (singleton_order S) (draw_sub (drift_nn hp) hu) (meter_le hp hu) _
    (E := fun w => J ≤ jumps S w) (fun _ h => meter_cross h u)

include g in
theorem many_end (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (he : 2*σ^2 ≤ Θ-elapsed u S) (J : ℝ) (y : X) :
    restricted (drift p) u (fun w => J ≤ jumps S w ∧ dest δ w = y) ≤
      Real.exp (-(J-4*d₀*elapsed u S))*(8/σ)^Fintype.card I := by
  refine maximal_end g (drift_half hp) hu hl hs hL (singleton_order S) ?_ (meter_le hp hu)
    (fun _ h => meter_cross h u) y
  exact fun A hA => by rw [mem_singleton.mp hA]; exact he

end AH.Census.Group.Heat.Motion
