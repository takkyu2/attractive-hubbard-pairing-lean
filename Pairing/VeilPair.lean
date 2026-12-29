module

public import Pairing.VeilLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-color intersection costs for an arbitrary decomposition of a request -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

theorem pair_fee (h : Joint μ d E (p^2)) (hf : Joint μ d F (p^2))
    (hp : 0 ≤ p) (hs : pack d S) (ht : T ⊆ S) :
    μ (fun o => seen E T o * seen F (S \ T) o) ≤ fee p S := by
  let V := fun o => seen E T o * seen F (S \ T) o
  have he : μ V ≤ fee (p^2) T := by
    refine (μ.mono fun o => ?_).trans (h T (hs.down ht))
    exact mul_le_of_le_one_right (bit_nn _) (bit_le _)
  have hg : μ V ≤ fee (p^2) (S \ T) := by
    refine (μ.mono fun o => ?_).trans (hf _ (hs.down sdiff_subset))
    exact mul_le_of_le_one_left (bit_nn _) (bit_le _)
  have hv : 0 ≤ μ V := μ.nonneg fun _ => mul_nonneg (bit_nn _) (bit_nn _)
  have hh := mul_le_mul he hg hv (fee_pos (sq_nonneg p) T)
  rw [← sq,fee,fee,mul_comm (∏ s ∈ T, (p ^ 2) ^ rad s), prod_sdiff ht] at hh
  have heq : fee (p^2) S = fee p S ^ 2 := by
    simp only [fee,← prod_pow,← pow_mul,Nat.mul_comm 2]
  exact le_of_sq_le_sq (hh.trans heq.le) (fee_pos hp _)

theorem split_seen (E F : Ω → Spot C → Prop) (S : Finset (Spot C)) (o : Ω) :
    seen (fun o s => E o s ∨ F o s) S o ≤
      ∑ T ∈ S.powerset, seen E T o * seen F (S \ T) o := by
  unfold seen
  by_cases h : ∀ s ∈ S, E o s ∨ F o s
  · let T := S.filter (E o)
    refine le_trans ?_ (single_le_sum (f := fun T => bit (∀ s ∈ T, E o s) *
      bit (∀ s ∈ S \ T, F o s)) (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))
      (mem_powerset.mpr (show T ⊆ S from filter_subset ..)))
    rw [← bit_and]
    exact bit_mono fun _ => ⟨fun _ hs => (mem_filter.mp hs).2, fun s hs =>
      (h s (mem_sdiff.mp hs).1).resolve_left fun he =>
        (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,he⟩)⟩
  rw [bit_false h]
  exact sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)

end AH.Veil
