module

public import Pairing.EmptyPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # At fixed volume every bounded list of reserved measurement rows is free with vanishing error -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Records Panel Wire


open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n N k : ℕ}
  {a b : Fin (side n)} {ε : ℝ}
local notation "Ω" => Record X (side n)
local notation "W" => original δ t U μ β i

variable {U β}

theorem idle_tail (k : ℕ) (hU : 0 < U) (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, N = side n →
      ∀ (V : Finset (Fin (side n))) (E : Finset (Record X (side n))), V.card ≤ k →
        (∀ T ∈ E, ∃ v ∈ V, T v ≠ none) → ∑ T ∈ E, W T ≤ ε := by
  have hh := (few_pins δ t μ i hU hβ).const_mul (k:ℝ)
  rw [mul_zero] at hh
  filter_upwards [Records.mass_nonneg X hU.le hβ.le,hh.eventually (ge_mem_nhds hε)]
    with N hp hf n hN V E hv he
  subst N
  have hn (T : Record X (side n)) : 0 ≤ W T := mul_nonneg (hp T) (sq_nonneg _)
  let f (v : Fin (side n)) (T : Record X (side n)) := if T v ≠ none then W T else 0
  have ha (v T) : 0 ≤ f v T := by unfold f; split; exact hn _; exact le_rfl
  calc
    _ ≤ ∑ T ∈ E, ∑ v ∈ V, f v T := by
      apply sum_le_sum
      intro T hT
      obtain ⟨v,hv,hp⟩ := he T hT
      exact (show W T = f v T from (ite_eq_left hp).symm).le.trans
        (single_le_sum (fun v _ => ha v T) hv)
    _ ≤ ∑ v ∈ V, rowPrice δ t U μ β i v := by
      rw [sum_comm]
      exact sum_le_sum fun v _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ E) fun _ _ _ => ha v _
    _ ≤ _ := by
      simp_rw [row_price]
      rw [sum_const,nsmul_eq_mul]
      apply le_trans _ hf
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (sum_nonneg fun T _ =>
        mul_nonneg (by unfold lost dt; positivity) (hn _))

end AH.Sweep
