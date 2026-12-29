module

public import Pairing.PolyCore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Triangularity of the polymer transform and local uniqueness -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

theorem below (h : S.Nonempty) (hs : P.present S T) : T \ S.biUnion P.used ⊂ T := by
  refine ⟨sdiff_subset,fun h' => ?_⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,hx⟩ := P.consumes i
  exact (mem_sdiff.mp (h' (hs i hi (P.inside i hx)))).2 (mem_biUnion.mpr ⟨i,hi,hx⟩)

theorem split (U : Finset I) (f : Finset X → ℝ) (T : Finset X) :
    P.apply U f T = f T + ∑ S ∈ U.powerset.erase ∅, P.layer S f T := by
  rw [at_set,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset U))]
  simp [layer,mix,present]

theorem local_unique (he : ∀ R ⊆ T, P.apply U f R = P.apply U g R) :
    f T = g T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hh := he _ Subset.rfl
    rw [P.split,P.split] at hh
    suffices hu : ∑ S ∈ U.powerset.erase ∅, P.layer S f T =
        ∑ S ∈ U.powerset.erase ∅, P.layer S g T by
      rw [hu] at hh
      exact add_right_cancel hh
    refine sum_congr rfl fun S hS => ?_
    unfold layer
    split
    · rename_i h
      exact congrArg ((∏ i ∈ S, P.amount i) * ·) (ih _ (P.below (nonempty_iff_ne_empty.mpr
        (mem_erase.mp hS).1) h.2) (fun R hR => he R (hR.trans sdiff_subset)))
    rfl

theorem injective (U : Finset I) : Injective (P.apply U) :=
  fun _ _ h => funext fun _ => P.local_unique (U := U) (fun R _ => congrFun h R)

variable [Fintype X]
def solve (U : Finset I) (k : Finset X → ℝ) :=
  Classical.choose ((LinearMap.surjective_of_injective (P.injective U)) k)

theorem eqn (U : Finset I) (k : Finset X → ℝ) :
    P.apply U (P.solve U k) = k :=
  Classical.choose_spec ((LinearMap.surjective_of_injective (P.injective U)) k)

def residual (U : Finset I) := P.solve U (fun _ => 1)
theorem identity (U : Finset I) (T : Finset X) :
    ∑ S ∈ U.powerset, P.layer S (P.residual U) T = 1 :=
  congrFun (P.eqn U (fun _ => 1)) T

end System
end AH.Cluster
