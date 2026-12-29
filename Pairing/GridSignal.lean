module

public import Pairing.GridMoment
import Mathlib.Tactic.Ring

/-! # The physical pair numerator is an adjugate entry, also at singular matrices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X : Type} [Fintype X] {n m : ℕ}

theorem prefix_jump (R : Fin n → Row X) (z x y : X) :
    sparse (prepend (jump x y) R) =
    (sparse (prepend (waitAt z) R)).updateRow (0,y) (Pi.single (0,x) 1) := by
  ext ⟨i,u⟩ j
  rw [sparse,sparse,Matrix.updateRow_apply,Wick.Clock.row]
  refine Fin.cases ?_ (fun k => ?_) i
  · by_cases h : u = y
    · subst u
      simp only [Function.comp_apply,prepend,Fin.cons_zero,jump,ite_true,zero_mul,one_mul,
        zero_add,Pi.single_apply]
      split_ifs <;> simp_all
    simp [Function.comp_apply,prepend,Fin.cons_zero,jump,h,Ne.symm h,Wick.Clock.row,waitAt]
  simp [prepend,Wick.Clock.row]

def tailRows (z : X) (R : Fin n → Fin m → Row X) :=
  flatten (fun i => Fin.snoc (α := fun _ => Row X) (R i) (waitAt z))

theorem tail_run (z : X) (R : Fin n → Fin m → Row X) :
    run (tailRows z R) 0 = ordered (fun i => run (R i) 0) := by
  rw [← regroup_plain z R]
  rw [show plain (padded z R) = (fun i => ((padded z R) i).action 0) from funext (plain_apply _)]
  change _ = run (prepend (waitAt z) (tailRows z R)) 0
  rw [prefixed,wait_action,one_mul]

theorem sparse_value (R : Fin (n+1) → Row X) :
    (sparse R).det = (run R 0).trace := by
  have h : (sparse R).det = (ordered (plain R)).trace := (Wick.Clock.trace_eq_det ..).symm
  rw [h]
  rw [show plain R = (fun i => (R i).action 0) from funext (plain_apply _)]
  rfl

theorem grid_cofactor (z x y : X) (R : Fin n → Fin m → Row X) :
    (sparse (padded z R)).adjugate (0,x) (0,y) =
    (transfer x y * ordered (fun i => run (R i) 0)).trace := by
  rw [adjugate_apply]
  change ((sparse (prepend (waitAt z) (tailRows z R))).updateRow _ _).det = _
  rw [← prefix_jump,sparse_value,prefixed,jump_action,tail_run]

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem cofactor_identity (T : Record X n) (x y : X) :
    (spacetime δ t U μ β i T).adjugate (0,x) (0,y) =
      value (prepend (jump x y) (rows δ t U μ β i T)) := by
  rw [spacetime,grid_cofactor,← value_eq,prefixed,jump_action,rows,concatenate]

theorem grid_correlation (x y : X) :
    Tendsto (fun n => (∑ T : Record X n, mass U β T *
      (spacetime δ t U μ β i T).adjugate (0,x) (0,y) ^ 2) /
      (∑ T : Record X n, mass U β T * (spacetime δ t U μ β i T).det ^ 2))
      atTop (𝓝 (G δ t U μ β x y)) := by
  simpa only [cofactor_identity,grid_value,marked,partition] using correlation_limit δ t U μ β i x y

end AH.Sweep
