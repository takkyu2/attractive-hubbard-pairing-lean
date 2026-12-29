module

public import Pairing.TripTicks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common finite sample space for contacts and the two microscopic clocks -/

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

abbrev Windows2 (A : B → Bin n) (A' : C → Bin n) (t : Trip X B C I) :=
  Slots A t.2.2.1 × Slots A' t.2.2.2

abbrev Route (X I : Type) (A : B → Bin n) (A' : C → Bin n) :=
  Σ t : Trip X B C I, Windows2 A A' t

def timed (a : Dial n X J) (a' : Dial n X J') (A : B → Bin n) (A' : C → Bin n)
    (δ : I → X) (x : X) (v : Route X I A A') :=
  timing a A δ x v.1.2.2.1 v.2.1 * timing a' A' δ v.1.2.1 v.1.2.2.2 v.2.2

variable {t : Trip X B C I} {v : Route X I A A'} {K₁ : Route X I A A' → ℝ}
local notation "Π₁" => timed a a' A A' δ x
local notation "F₁" => pay δ u u' P P' x y p s
local notation "Δ₁" => debit F₁ Π₁ K₁
local notation "F₀" => valid δ P P' x y p s

omit [Fintype I] [Fintype X] in
theorem timed_total (t : Trip X B C I) :
    subtotal Π₁ t = (∑ z, timing a A δ x t.2.2.1 z) *
                    (∑ z, timing a' A' δ t.2.1 t.2.2.2 z) := by
  simp only [subtotal,Fintype.sum_prod_type,timed,← mul_sum,← sum_mul]

omit [Fintype X] in
theorem priced (hu : ∀ b, 0 ≤ u b) (hu' : ∀ b, 0 ≤ u' b)
    (hk : ∀ v, K₁ v ∈ Set.Icc (0:ℝ) 1) : Priced F₁ Π₁ K₁ := by
  refine ⟨pay_nn hu hu',fun _ => mul_nonneg timing_nn timing_nn,fun t => ?_,hk⟩
  rw [timed_total]
  exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => timing_nn) timing_sub).trans timing_sub

omit [Fintype X] in
theorem booked (hv : Δ₁ v ≠ 0) : F₀ v.1 ∧
    timing a A δ x v.1.2.2.1 v.2.1 ≠ 0 ∧ timing a' A' δ v.1.2.1 v.1.2.2.2 v.2.2 ≠ 0 ∧
    K₁ v ≠ 0 := by
  simp only [debit,timed,mul_ne_zero_iff] at hv
  exact ⟨trace hv.1.1,hv.1.2.1,hv.1.2.2,hv.2⟩

omit [Fintype X] in
theorem paid (ht : F₀ t) :
    F₁ t = law (fun _ => 1) u t.2.2.1 * law (fun _ => 1) u' t.2.2.2 := by
  simp only [pay,part,ite_eq_left ht.1,ite_eq_left ht.2.1,ite_eq_left ht.2.2]

end Passage
end AH.Census.Group.Heat.Motion
