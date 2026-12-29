module

public import Pairing.PolyCore
import Mathlib.Tactic.Ring

/-! # Single insertion by moving a deletion past compatible terms -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

theorem narrow (hs : S ⊆ U) :
    S ⊆ P.near U i ↔ ∀ j ∈ S, P.apart i j := by
  exact ⟨fun h j hj => (mem_filter.mp (h hj)).2,
    fun h j hj => mem_filter.mpr ⟨hs hj,h j hj⟩⟩

theorem ready_iff (hs : ∀ j ∈ S, P.apart i j) :
    P.ready i ⊆ T \ S.biUnion P.used ↔ P.ready i ⊆ T := by
  refine ⟨fun h => h.trans sdiff_subset,fun h x hx => mem_sdiff.mpr ⟨h hx,?_⟩⟩
  intro hv
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (P.separate i j (hs j hj)) hx hj'

theorem add_layer (hi : i ∉ U) (hs : S ⊆ U) (f : Finset X → ℝ) (T : Finset X) :
    P.layer (insert i S) f T = if S ⊆ P.near U i then P.layer S (P.step i f) T else 0 := by
  have hn : i ∉ S := fun h => hi (hs h)
  have he : P.present (insert i S) T ↔ P.ready i ⊆ T ∧ P.present S T := by
    simp only [present,forall_mem_insert]
  rw [layer,P.mix_more hn,he]
  simp only [P.narrow hs]
  by_cases hu : ∀ j ∈ S, P.apart i j
  · have hd : T \ (insert i S).biUnion P.used = (T \ S.biUnion P.used) \ P.used i := by
      ext x
      simp only [biUnion_insert,mem_sdiff,mem_union]
      tauto
    rw [ite_eq_left hu,layer,step,prod_insert hn,hd]
    by_cases hm : P.mix S <;> by_cases hp : P.present S T <;>
      by_cases hr : P.ready i ⊆ T <;> simp only [P.ready_iff hu,iff_true_intro hu,hm,hp,hr,and_true,and_false,ite_true,ite_false] <;> ring
  simp [hu]

theorem more (hi : i ∉ U) (f : Finset X → ℝ) :
    P.apply (insert i U) f = P.apply U f + P.apply (P.near U i) (P.step i f) := by
  ext T
  rw [Pi.add_apply,at_set,sum_powerset_insert hi,at_set,at_set]
  congr 1
  rw [sum_congr rfl (fun S hS => P.add_layer hi (mem_powerset.mp hS) f T),
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  rw [mem_filter,mem_powerset,mem_powerset]
  exact and_iff_right_of_imp fun h => h.trans (filter_subset ..)

end System
end AH.Cluster
