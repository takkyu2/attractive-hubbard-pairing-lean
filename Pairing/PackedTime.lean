module

public import Pairing.GateAverage
public import Pairing.PhysicalCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A fixed-length string of one-colour fields at the end of an arc -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]


def raised (x : Fin k → X) := fun j => (f (x j))ᵀ
def lowered (y : Fin k → X) := fun j : Fin k => f (y j.rev)

theorem raised_product (x : Fin k → X) :
    ordered (raised x) = (Supply.removeAll x)ᵀ := by
  rw [Supply.removeAll,Matrix.transpose_list_prod,List.map_reverse,List.reverse_reverse,
    List.map_ofFn]
  rfl

theorem lowered_product (y : Fin k → X) :
    ordered (lowered y) = Supply.removeAll y := by
  unfold ordered Supply.removeAll
  congr 1
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  simp only [List.getElem_ofFn,List.getElem_reverse,List.length_ofFn,lowered]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

def runTime (M : Op X) (F : Fin n → Single X) : Op X :=
  ordered (fun j => M * twin (F j))

def spanTime (n : ℕ) (F : Fin k → Single X) : Fin (n+k) → Single X :=
  Fin.append (fun _ : Fin n => (1 : Single X)) F

theorem run_append (M : Op X) (F : Fin n → Single X) (G : Fin m → Single X) :
    runTime M (Fin.append F G) = runTime M F * runTime M G := by
  unfold runTime ordered
  rw [List.ofFn_add,List.prod_append]
  congr 2
  · exact congrArg List.ofFn (funext fun i => congrArg (fun A => M*twin A) (Fin.append_left F G i))
  exact congrArg List.ofFn (funext fun i => congrArg (fun A => M*twin A) (Fin.append_right F G i))

theorem run_span (M : Op X) (F : Fin k → Single X) (n : ℕ) :
    runTime M (spanTime n F) = M^n * runTime M F := by
  rw [spanTime,run_append]
  simp only [runTime,twin_one,mul_one,ordered,List.ofFn_const,List.prod_replicate]

theorem run_unit (F : Fin k → Single X) : runTime 1 F = twin (ordered F) := by
  simp only [runTime,one_mul,twin_product]

theorem run_limit (F : Fin k → Single X) (M : ℕ → Op X)
    (hm : Tendsto M atTop (𝓝 1)) :
    Tendsto (fun n => runTime (M n) F) atTop (𝓝 (twin (ordered F))) := by
  rw [← run_unit]
  apply (show Continuous (fun A => runTime A F) from ?_).continuousAt.tendsto.comp hm
  induction k with
  | zero => simp [runTime,ordered,continuous_const]
  | succ k ih =>
    simp only [runTime,ordered,List.ofFn_succ,List.prod_cons]
    exact (continuous_id.mul continuous_const).mul (ih (fun i => F i.succ))

end AH.Sweep
