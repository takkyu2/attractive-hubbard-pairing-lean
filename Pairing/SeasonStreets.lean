module

public import Pairing.SeasonWinter
public import Pairing.EditionPinThree
public import Pairing.EditionPinTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Edge length and degree for the actual cubic and square comparison graphs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Cubic

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design.Dilute.Schedule

private theorem edge_member {C E : Type} [Fintype E] {u v : E → C} {e : E} {z : Bool} {x : C}
    (h : e ∈ univ.filter fun a => Label.endCell u v a z = x) :
    Label.endCell u v e z = x := (mem_filter.mp h).2

theorem cubic_streets (n : ℕ) :
    Streets Cubic.gap (@Link.src n) Link.dst := by
  refine ⟨Link.close,?_⟩
  intro z x
  refine le_trans ?_ (Cubic.ball_card x 3)
  cases z
  · refine card_le_card_of_injOn Link.dst (fun e he => Cubic.inside.mpr ?_) ?_
    · have hh : e.src = x := (edge_member he)
      rw [← hh]
      exact e.close
    intro e he f hf h
    exact Link.unique ((edge_member he).trans (edge_member hf).symm) h
  refine card_le_card_of_injOn Link.src (fun e he => Cubic.inside.mpr ?_) ?_
  · have hh : e.dst = x := (edge_member he)
    rw [← hh,Cubic.reverse]
    exact e.close
  intro e he f hf h
  exact Link.unique h ((edge_member he).trans (edge_member hf).symm)

theorem planar_streets (n : ℕ) :
    Streets dist (@Prod.fst (QXY.Site n) Bool) QXY.tip := by
  refine ⟨fun e => ?_,?_⟩
  · rw [dist_symm]
    exact (dist_tip _).trans (by decide)
  intro z x
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
  intro e he f hf h
  refine Prod.ext ?_ h
  have hh := (edge_member he).trans (edge_member hf).symm
  cases z
  · exact hh
  change e.1 + QXY.step e.2 = f.1 + QXY.step f.2 at hh
  rw [h] at hh
  exact add_right_cancel hh

end Design.Dilute.Schedule

end AH.Mosaic.Atlas
