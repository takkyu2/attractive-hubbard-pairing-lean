module

public import Pairing.LaneLive
public import Pairing.LaneMix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supply witnesses may ignore null permutations and trajectories -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

open Veil
variable {ρ : C → C → ℕ} {H : ℝ}

omit [Fintype C] in
theorem certify (P : ∀ j, (S.L j).Perm → (S.L j).Paths → Spot C → Prop)
    (hb : ∀ j r f s, P j r f s → s.1 < k)
    (hc : ∀ j r f c, S.cost j r f ≠ 0 → S.short H j r c → ∃ i, P j r f (i,c))
    (he : ∀ U, pack ρ U →
       S.sum (fun j r f => bit (∀ s ∈ U, P j r f s)) ≤ S.closedMass * Veil.fee a U) :
    S.marks H ρ a := by
  let D := fun j r f (s : Spot C) => P j r f s ∨ (S.cost j r f = 0 ∧ s.1 = 0)
  refine ⟨D,k+1,?_,?_,?_⟩
  · intro j r f s h
    exact h.elim (fun e => (hb j r f s e).trans (Nat.lt_succ_self _))
      (fun e => by rw [e.2]; omega)
  · intro j r f c h
    by_cases hh : S.cost j r f = 0
    · exact ⟨0,.inr ⟨hh,rfl⟩⟩
    obtain ⟨i,hi⟩ := hc j r f c hh h
    exact ⟨i,.inl hi⟩
  intro U hu
  refine le_trans (le_of_eq ?_) (he U hu)
  rw [cost_sum,cost_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun f _ => ?_
  by_cases hh : S.cost j r f = 0 <;> simp [D,hh]

end Sheet
end AH.Fibre.Lane
