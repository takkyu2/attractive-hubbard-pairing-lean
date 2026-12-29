module

public import Pairing.PolyDown

/-! # Removing an edge and all types that need it commutes with the inverse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

def omitAt (U : Finset I) (x : X) := U.filter fun i => x ∉ P.ready i

theorem drop_layer (S : Finset I) (x : X) (f : Finset X → ℝ) (T : Finset X)
    (hs : S ⊆ P.omitAt U x) :
    P.layer S (fun R => f (R.erase x)) T = P.layer S f (T.erase x) := by
  have he : P.present S (T.erase x) ↔ P.present S T := by
    refine ⟨fun h i hi => (h _ hi).trans (erase_subset ..),fun h i hi y hy =>
      mem_erase.mpr ⟨fun eh => (mem_filter.mp (hs hi)).2 (eh ▸ hy),h _ hi hy⟩⟩
  have hd : (T \ S.biUnion P.used).erase x = T.erase x \ S.biUnion P.used := by
    ext y
    simp only [mem_erase,mem_sdiff,and_assoc]
  simp only [layer,hd,he]

theorem drop_eq (U : Finset I) (f : Finset X → ℝ) (x : X) (T : Finset X) :
    P.apply (P.omitAt U x) (fun R => f (R.erase x)) T = P.apply U f (T.erase x) := by
  rw [at_set,at_set]
  refine Eq.trans (sum_congr rfl (fun S hS =>
    P.drop_layer S x f T (mem_powerset.mp hS))) (sum_subset ?_ ?_)
  · exact fun S hS => mem_powerset.mpr ((mem_powerset.mp hS).trans (filter_subset ..))
  intro S hs hn
  rw [layer]
  apply ite_eq_right
  intro hh
  exact hn (mem_powerset.mpr (fun i hi => mem_filter.mpr
    ⟨mem_powerset.mp hs hi,fun hx => (mem_erase.mp (hh.2 i hi hx)).1 rfl⟩))

variable [Fintype X]
theorem omit_eq (U : Finset I) (x : X) (T : Finset X) :
    P.residual (P.omitAt U x) T = P.residual U (T.erase x) := by
  suffices h : P.residual (P.omitAt U x) = fun R => P.residual U (R.erase x) from congrFun h T
  apply P.injective (P.omitAt U x)
  ext R
  rw [P.drop_eq,residual,P.eqn,residual,P.eqn]

end System
end AH.Cluster
