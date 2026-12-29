module

public import Pairing.IdleRows
public import Pairing.Sampled
import Mathlib.Tactic.Ring

/-! # Equalities between arbitrary cut probes and entries of one common inverse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Wick

variable {n m : ℕ} {X : Type} [Fintype X] (z : X) (R : Fin n → Fin m → Row X)

theorem regroup_probes (v w : Fin n) (x y : X) :
    probe (plain (padded z R)) (tick m v) (tick m w) x y =
    probe (fun i => run (R i) 0) v w x y := by
  have h0 (a : Fin n) : (0 : Fin (n*(m+1)+1)) ≠ tick m a := (Fin.succ_ne_zero _).symm
  rw [probe,probe,regroup_plain,regroup]
  simp only [source,Wick.swap,(tick_strict m).lt_iff_lt,(tick_strict m).injective.eq_iff,
    ite_eq_right (h0 _),ite_eq_right (between _ _ _),plain_apply,padded_first,padded_tick,
    wait_action,padded_row,one_mul,mul_one,run]

theorem grid_probe (v w : Fin n) (h : v ≠ w) (x y : X) :
    (sparse (padded z R))⁻¹ (tick m v,x) (tick m w,y) =
    -probe (fun i => run (R i) 0) v w x y := by
  rw [← regroup_probes z R]
  exact Wick.Clock.read_any _ _ _ _ _ _ ((tick_strict m).injective.ne h)
    (by simp [padded_tick,waitAt]) (by simp [padded_tick,waitAt]) x y

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X)
  (t U μ β : ℝ) (i : I)

def spacetime (T : Records.Record X n) :=
  sparse (padded 0 (fun j => program δ t U μ β i (dt n) (T j)))

theorem grid_value (T : Records.Record X n) :
    (spacetime δ t U μ β i T).det = value (rows δ t U μ β i T) := by
  rw [spacetime,sparse_det,← value_eq,rows,concatenate]

theorem grid_entry (T : Records.Record X n) (v w : Fin n) (h : v ≠ w) (x y : X) :
    (spacetime δ t U μ β i T)⁻¹ (tick (width X I) v,x) (tick (width X I) w,y) =
    -probe (board δ t U μ β i T) v w x y := by
  rw [spacetime,grid_probe _ _ _ _ h]
  simp only [run_init]
  rfl

end AH.Sweep
