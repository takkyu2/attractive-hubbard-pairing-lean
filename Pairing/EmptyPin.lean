module

public import Pairing.RideIdle
public import Pairing.ClockShift
public import Pairing.RecordDerivative
public import Pairing.FractionPins
import Mathlib.Tactic.Positivity

/-! # The cost of a prescribed pinned row equals the mean fraction of occupied rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Records Panel Wire


open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n N k : ℕ}
  {a b : Fin (side n)} {ε : ℝ}
local notation "Ω" => Record X (side n)
local notation "W" => original δ t U μ β i

theorem rot_original (T : Ω) (z : Coord n) :
    W (T ∘ rotateSlots z) = W T := by
  have hm : Records.mass U β (T ∘ rotateSlots z) = Records.mass U β T :=
    Equiv.prod_comp (rotateSlots z) (fun j =>
      rates (β*U/2) (β*U/2 * Fintype.card X) (dt (side n)) (T j))
  unfold Panel.original
  rw [hm,grid_value,grid_value,weight_eq,weight_eq,word,word,chain_val,chain_val]
  rw [rotate_prod (fun i' => (letters δ t U μ β i (dt (side n)) (T i')).val) z]
  rfl

def rowPrice (a : Fin (side n)) := ∑ T : Ω, if T a ≠ none then W T else 0

theorem row_final (a : Fin (side n)) :
    rowPrice δ t U μ β i a = rowPrice δ t U μ β i (finalSlot n) := by
  let e : Equiv.Perm (Record X (side n)) := (toLast a).symm.arrowCongr (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun T => ?_
  change _ = if (T ∘ toLast a) (finalSlot n) ≠ none then W (T ∘ toLast a) else 0
  rw [Function.comp_apply,toLast_value,toLast,rot_original]

theorem row_price (a : Fin (side n)) :
    rowPrice δ t U μ β i a = ∑ T : Ω, lost T * W T := by
  have he := row_final δ t U μ β i (n := n)
  have ht : (side n:ℝ) ≠ 0 := by unfold side; positivity
  calc
    _ = dt (side n) * ∑ j : Fin (side n), rowPrice δ t U μ β i j := by
      simp_rw [he]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,dt,inv_mul_cancel_left₀ ht]
    _ = _ := by
      unfold rowPrice
      rw [sum_comm,Finset.mul_sum]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,lost,mul_assoc]
      rfl

end AH.Sweep
