module

public import Pairing.TripLegs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact mass of the ordinary and the two broken routes in a common path space -/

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

theorem pay_sum :
    ∑ t, pay δ u u' P P' x y p s t = bridge (leg δ u P) (leg δ u' P') x y p s := by
  simp only [Fintype.sum_prod_type,pay,← ite_sum_zero,← mul_sum,← sum_mul,part_sum]
  cases s with
  | none =>
    refine sum_congr rfl fun e _ => ?_
    rw [sum_eq_single e]
    · exact ite_eq_left (show middle p e e none from rfl)
    · intro f _ h
      exact ite_eq_right (show ¬ middle p e f none from Ne.symm h)
    simp
  | some z =>
    rw [sum_eq_single (p z)]
    · rw [sum_eq_single (p (!z))]
      · exact ite_eq_left (show middle p (p z) (p (!z)) (some z) from ⟨rfl,rfl⟩)
      · intro f _ h
        exact ite_eq_right (show ¬ middle p (p z) f (some z) from fun he => h he.2)
      simp
    · intro e _ h
      exact sum_eq_zero fun f _ =>
        ite_eq_right (show ¬ middle p e f (some z) from fun he => h he.1)
    simp

def valid (δ : I → X) (P : X → X → Word B I → Prop) (P' : X → X → Word C I → Prop)
    (x y : X) (p : Bool → X) (s : Option Bool) (t : Trip X B C I) :=
  middle p t.1 t.2.1 s ∧ (P x t.1 t.2.2.1 ∧ dest δ t.2.2.1 = t.1 - x) ∧
    P' t.2.1 y t.2.2.2 ∧ dest δ t.2.2.2 = y - t.2.1

omit [Fintype X] in
theorem trace {t : Trip X B C I} (ht : pay δ u u' P P' x y p s t ≠ 0) :
    valid δ P P' x y p s t := by
  unfold pay part at ht
  split_ifs at ht <;> simp_all only [valid,zero_mul,mul_zero,ne_eq,not_true_eq_false,
    and_self]

end Passage
end AH.Census.Group.Heat.Motion
