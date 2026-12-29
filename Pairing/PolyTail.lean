module

public import Pairing.PolyPay
import Mathlib.Tactic.Positivity

/-! # Joint probability of any list of distinct terms, with no restriction on the volume -/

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
def event (U S : Finset I) (T : Finset X) :=
  ∑ V ∈ U.powerset.filter (fun V => S ⊆ V), P.layer V (P.residual U) T

variable (hs : P.Small w)
include hs

theorem more_event (hi : i ∉ S) (U : Finset I) (T : Finset X) :
    P.event U (insert i S) T ≤ P.price i * P.event U S T := by
  let D := U.powerset.filter fun V => insert i S ⊆ V
  let f (V : Finset I) := V.erase i
  have h (V : Finset I) (hv : V ∈ D) : i ∈ V :=
    (mem_filter.mp hv).2 (mem_insert_self ..)
  have hn : 0 ≤ P.price i := mul_nonneg (P.nn i) (by positivity)
  have hu : D.image f ⊆ U.powerset.filter (fun V => S ⊆ V) := by
    intro V hv
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp h₁)),
      fun j hj => mem_erase.mpr ⟨fun he => hi (he ▸ hj),h₂ (mem_insert_of_mem hj)⟩⟩
  have he : Set.InjOn f D := by
    intro W hw V hv he
    exact (insert_erase (h _ hw)).symm.trans ((congrArg (insert i) he).trans (insert_erase (h _ hv)))
  rw [event,event,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun W _ _ =>
    mul_nonneg hn (P.weight_nn hs U W T)))
  rw [sum_image he]
  exact sum_le_sum fun V hv => by
    simpa only [f,insert_erase (h _ hv)] using
      P.prescribed hs U (show i ∉ V.erase i by simp) T

theorem simultaneous (U S : Finset I) (T : Finset X) : P.event U S T ≤ ∏ i ∈ S, P.price i := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [event,empty_subset,filter_true,prod_empty]
    exact (P.identity U T).le
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact (P.more_event hs hi U T).trans (mul_le_mul_of_nonneg_left ih
      (mul_nonneg (P.nn i) (by positivity)))

end System
end AH.Cluster
