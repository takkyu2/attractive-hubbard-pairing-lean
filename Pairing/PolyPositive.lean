module

public import Pairing.PolyFactor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive local residuals and two-sided comparison for every support -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

namespace System
variable (P : System I X)

theorem stable_of_pairs (hf : 0 < f ∅) (h : ∀ T x, 0 < f (T.erase x) → holds (f T) (f (T.erase x))) :
    stable f := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hp : 0 < f T := by
      rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · exact hf
      exact (half_pos (ih _ (erase_ssubset hx)).1).trans_le (h T x (ih _ (erase_ssubset hx)).1).1
    refine ⟨hp,fun R hR => ?_⟩
    by_cases he : T ⊆ R
    · rw [Subset.antisymm hR he,abs_of_pos hp]
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he
    have ht : R ⊆ T.erase x := fun y hy => mem_erase.mpr ⟨fun h => hx' (h ▸ hy),hR hy⟩
    apply ((ih _ (erase_ssubset hx)).2 R ht).trans
    have hd := card_erase_add_one hx
    have hh : (2:ℝ)^T.card = 2^(T.erase x).card * 2 := by rw [← pow_succ,hd]
    rw [hh,← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [(h T x (ih _ (erase_ssubset hx)).1).1]) (by positivity)

variable [Fintype X]
theorem initial (U : Finset I) : P.residual U ∅ = 1 := by
  have he := congrFun (P.eqn U (fun _ => 1)) ∅
  rw [P.split] at he
  have hz : ∑ S ∈ U.powerset.erase ∅, P.layer S (P.residual U) ∅ = 0 := by
    apply sum_eq_zero
    intro S hS
    rw [layer]
    exact ite_eq_right fun h => (P.below (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1) h.2).2
      (empty_subset _)
  exact (add_zero _).symm.trans ((congrArg (P.residual U ∅ + ·) hz.symm).trans he)

theorem positive (hs : P.Small w) (U : Finset I) :
    stable (P.residual U) ∧
    ∀ T x, holds (P.residual U T) (P.residual U (T.erase x)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hp (T : Finset X) (x : X) (h₀ : 0 < P.residual U (T.erase x)) : holds (P.residual U T) (P.residual U (T.erase x)) := by
      by_cases he : U ⊆ P.omitAt U x
      · have hv := P.omit_eq U x T
        rw [show P.omitAt U x = U from Subset.antisymm (filter_subset ..) he] at hv
        rw [← hv]
        rw [← hv] at h₀
        exact ⟨by linarith,by linarith⟩
      exact P.factor hs U x (ih _ ⟨filter_subset ..,he⟩).1 T
    have ht := stable_of_pairs (by rw [P.initial]; norm_num) hp
    exact ⟨ht,fun T x => hp T x (ht (T.erase x)).1⟩

end System
end AH.Cluster
