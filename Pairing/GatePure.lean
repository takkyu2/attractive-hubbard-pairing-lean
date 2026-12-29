module

public import Pairing.TimedRows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Wick's identity applies to every rank-one gate -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH
open GibbsTrace Records Wick

variable {X I : Type} [Fintype X]

theorem Wick.gate_pure (x y : X) (a b : ℝ) : Pure (gate x y a b) := by
  let B := transfer x y
  have he : gate x y a b ⊗ₖ gate x y a b =
      a • a • (1 : Op X) + a • b • (onL B + onR B) + b • b • (B ⊗ₖ B) := by
    change (a • (1 : Single X) + b • B) ⊗ₖ (a • (1 : Single X) + b • B) =
      a • a • (1 : Op X) + a • b • (B ⊗ₖ 1 + 1 ⊗ₖ B) + b • b • (B ⊗ₖ B)
    simp only [add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,one_kronecker_one]
    module
  have hb : Commute (copier X) (onL B + onR B) := sub_eq_zero.mp (exchange x y)
  have hc : Commute (copier X) (B ⊗ₖ B) := pure_transfer x y
  rw [Pure,he]
  exact (((Commute.one_right _).smul_right a |>.smul_right a).add_right
    ((hb.smul_right b).smul_right a)).add_right ((hc.smul_right b).smul_right b)

namespace Sweep

theorem run_pure {n : ℕ} (R : Fin n → Row X) (r : ℝ) : Pure (run R r) :=
  pure_prod (T := fun j => (R j).action r) (fun _ => gate_pure ..)

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ β : ℝ) (i : I)

theorem letters_pure (u : ℝ) (p : Mark X) : Pure (letters δ t U μ β i u p).val := by
  rw [← run_init]
  exact run_pure _ _

end Sweep
end AH
