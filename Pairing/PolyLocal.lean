module

public import Pairing.PolyDown

/-! # Only weights fully visible on the frozen edges enter the residual -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

variable [Fintype X]
theorem local_residual {Q : System I X} (h₁ : P.apart = Q.apart) (h₂ : P.used = Q.used)
    (h₃ : P.ready = Q.ready) (ha : ∀ i ∈ U, P.ready i ⊆ T → P.amount i = Q.amount i) :
    P.residual U T = Q.residual U T := by
  apply P.local_unique (U := U)
  intro R hR
  have he : P.apply U (P.residual U) R = Q.apply U (Q.residual U) R := by
    rw [residual,P.eqn,residual,Q.eqn]
  apply he.trans
  rw [at_set,at_set]
  refine sum_congr rfl fun S hS => ?_
  have hm : Q.mix S = P.mix S := by rw [mix,mix,h₁]
  have hp : Q.present S R = P.present S R := by rw [present,present,h₃]
  rw [layer,layer,hm,hp,h₂]
  split
  · rename_i hh
    exact congrArg (· * Q.residual U _) (prod_congr rfl fun i hi =>
      (ha i (mem_powerset.mp hS hi) ((hh.2 i hi).trans hR)).symm)
  rfl

end System
end AH.Cluster
