module

public import Pairing.BlendLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An individual trajectory through two independent half-intervals -/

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

abbrev Trip (X B C I : Type) := X × X × Word B I × Word C I

def middle (p : Bool → X) (e f : X) : Option Bool → Prop
  | none => e = f
  | some z => e = p z ∧ f = p (!z)

def part (δ : I → X) (u : B → ℝ) (P : X → X → Word B I → Prop)
    (x y : X) (w : Word B I) :=
  if P x y w ∧ dest δ w = y-x then law (fun _ => 1) u w else 0

def pay (δ : I → X) (u : B → ℝ) (u' : C → ℝ) (P : X → X → Word B I → Prop)
    (P' : X → X → Word C I → Prop) (x y : X) (p : Bool → X) (s : Option Bool)
    (t : Trip X B C I) :=
  if middle p t.1 t.2.1 s then
    part δ u P x t.1 t.2.2.1 * part δ u' P' t.2.1 y t.2.2.2 else 0

def bridge (P Q : X → X → ℝ) (x y : X) (p : Bool → X) : Option Bool → ℝ
  | none => joined P Q x y
  | some z => broken P Q x y (p z) (p (!z))

omit [Fintype X] in
theorem part_nn (hu : ∀ b, 0 ≤ u b) (w : Word B I) : 0 ≤ part δ u P x y w := by
  unfold part
  split
  · exact law_nn (fun _ => zero_le_one) hu _
  exact le_rfl

omit [Fintype X] in
theorem pay_nn (hu : ∀ b, 0 ≤ u b) (hu' : ∀ b, 0 ≤ u' b)
    (t : Trip X B C I) : 0 ≤ pay δ u u' P P' x y p s t := by
  unfold pay
  split
  · exact mul_nonneg (part_nn hu _) (part_nn hu' _)
  exact le_rfl

omit [Fintype X] in
theorem part_sum : ∑ w, part δ u P x y w = leg δ u P x y := by
  unfold leg restricted
  refine sum_congr rfl fun w _ => ?_
  by_cases h : P x y w ∧ dest δ w = y-x <;> simp only [part,h,ite_false]


end Passage
end AH.Census.Group.Heat.Motion
