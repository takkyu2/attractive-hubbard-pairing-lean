module

public import Pairing.TripCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrate all microscopic clock choices inside each pair of discrete words -/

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

def subtotal (W : (Σ t, Γ t) → ℝ) (t : Trip X B C I) := ∑ v, W ⟨t,v⟩

omit [AddCommGroup X] in
theorem total : ∑ a, W a = ∑ t, subtotal W t := Fintype.sum_sigma _

theorem lower (hl : ∀ t, pay δ u u' P P' x y p s t ≤ subtotal W t) :
    bridge (leg δ u P) (leg δ u' P') x y p s ≤ ∑ a, W a := by
  rw [← pay_sum,total]
  exact sum_le_sum fun t _ => hl t

theorem upper (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p s t) :
    (∑ a, W a) ≤ bridge (leg δ u P) (leg δ u' P') x y p s := by
  rw [← pay_sum,total]
  exact sum_le_sum fun t _ => hu t

theorem omitted {F : (Σ t, Γ t) → Prop} [DecidablePred F]
    (hn : ∀ v, 0 ≤ W v) (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p s t)
    (he : ∀ v, F v → W v ≠ 0 → ¬ok Q Q' x y v.1) :
    (∑ v, if F v then W v else 0) ≤
      bridge (leg δ u P) (leg δ u' P') x y p s -
        bridge (leg δ u (trimLeg P Q)) (leg δ u' (trimLeg P' Q')) x y p s := by
  rw [Fintype.sum_sigma,loss]
  refine sum_le_sum fun t _ => ?_
  by_cases hh : ok Q Q' x y t
  · rw [ite_eq_right (not_not.mpr hh)]
    exact (sum_eq_zero fun v _ => by
      split
      · exact Classical.byContradiction fun hw => he _ (by assumption) hw hh
      rfl).le
  rw [ite_eq_left hh]
  exact le_trans (sum_le_sum fun v _ => by split; exact le_rfl; exact hn _) (hu t)

end Passage
end AH.Census.Group.Heat.Motion
