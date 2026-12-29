module

public import Pairing.TripSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The loss from imposing two extra admissibility tests is a single path event -/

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

variable {Γ : Trip X B C I → Type} [∀ t, Fintype (Γ t)]
    {W : (Σ t, Γ t) → ℝ} {t : Trip X B C I}

def ok (Q : X → X → Word B I → Prop) (Q' : X → X → Word C I → Prop)
    (x y : X) (t : Trip X B C I) := Q x t.1 t.2.2.1 ∧ Q' t.2.1 y t.2.2.2

omit [Fintype X] in
theorem part_cut {w : Word B I} :
    part δ u (trimLeg P Q) x y w =
      if Q x y w then part δ u P x y w else 0 := by
  by_cases hh : Q x y w <;> simp [part,trimLeg,hh]

omit [Fintype X] in
theorem cut :
    pay δ u u' (trimLeg P Q) (trimLeg P' Q') x y p s t =
      if ok Q Q' x y t then pay δ u u' P P' x y p s t else 0 := by
  by_cases h : Q x t.1 t.2.2.1 <;> by_cases h' : Q' t.2.1 y t.2.2.2 <;>
    simp [pay,part_cut,ok,h,h']

theorem loss :
    bridge (leg δ u P) (leg δ u' P') x y p s -
      bridge (leg δ u (trimLeg P Q)) (leg δ u' (trimLeg P' Q')) x y p s =
        ∑ t, if ¬ok Q Q' x y t then pay δ u u' P P' x y p s t else 0 := by
  rw [← pay_sum,← pay_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases he : ok Q Q' x y t <;> simp [cut,he]

end Passage
end AH.Census.Group.Heat.Motion
