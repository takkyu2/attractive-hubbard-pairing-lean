module

public import Pairing.TripTicks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clock calibration contributes an additive single-row log correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

def adjustment (a : Dial n X J) (A : B → Bin n) (δ : I → X) (u : B → ℝ)
    (x : X) (w : Word B I) :=
  ∑ l : Steps w, Real.log (rate a A δ x w l/u l.val)

def pulses (a : Dial n X J) (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (z : Slots A w) :=
  ∏ l : Steps w, liveAmplitude a.T (A l.val) a.R (hop a A δ x w l).arrival
    (hop a A δ x w l).departure a.t a.β (z l).val ^ 2

variable {z : Slots A w}
local notation "W₁" => timing a A δ x w
local notation "R₁" => rate a A δ x w
local notation "L₁" => adjustment a A δ u x w
local notation "Π₁" => pulses a A δ x w
local notation "d₀" => (Fintype.card I:ℝ)
omit [Fintype X]

omit [Fintype I] in
theorem steps_card : Fintype.card (Steps w) = jumps univ w := by
  rw [jumps,← Fintype.card_subtype]

omit [Fintype I] in
theorem adjust_le (hη : 0 < η) (he : 12*η ≤ 1) (ha : Accurate a A δ u η x w) :
    |L₁| ≤ (jumps univ w:ℝ) * (12*η) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 12*η) fun l _ => (drift hη he (ha l)).2.2).trans_eq ?_
  rw [sum_const,card_univ,steps_card,nsmul_eq_mul]

omit [Fintype I] in
theorem pulses_rate (hz : W₁ z ≠ 0) : Π₁ z = (∏ l : Steps w, R₁ l) * W₁ z := by
  unfold timing
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun l _ => split_time (timing_support hz l).1

theorem law_steps :
    law (fun _ => 1) u w = Real.exp (-(2*d₀)*(∑ b, u b)) * ∏ l : Steps w, u l.val := by
  simp only [law,plain_chance,poisson,prod_mul_distrib,← Real.exp_sum,← mul_sum]
  refine congrArg (Real.exp (-(2*d₀)*(∑ b, u b)) * ·) (Eq.symm ?_)
  refine Fintype.prod_of_injective (@Subtype.val _ (fun b => w b ≠ none))
    Subtype.val_injective _ _ ?_ ?_
  · intro b hb
    exact ite_eq_left (of_not_not fun h => hb ⟨⟨b,h⟩,rfl⟩)
  intro l
  exact (ite_eq_right l.property).symm

theorem single_law (hη : 0 < η) (he : 12*η ≤ 1) (ha : Accurate a A δ u η x w)
    (hz : W₁ z ≠ 0) :
    law (fun _ => 1) u w * W₁ z * Real.exp L₁ =
      Real.exp (-(2*d₀)*(∑ b, u b)) * Π₁ z := by
  have hh : (∏ l : Steps w, u l.val) * Real.exp L₁ = ∏ l : Steps w, R₁ l := by
    rw [adjustment,Real.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    obtain ⟨hu,hr,_⟩ := drift hη he (ha l)
    rw [Real.exp_log (div_pos hr hu),mul_div_cancel₀ _ hu.ne']
  rw [law_steps,pulses_rate hz,← hh]
  ring

end Passage
end AH.Census.Group.Heat.Motion
