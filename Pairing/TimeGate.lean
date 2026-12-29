module

public import Pairing.VisitingSites
import Mathlib.Tactic.Positivity

/-! # Visits in only the bins of a specified subinterval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u w : Stamp (side n) (Sweep.width X I)}

local notation "E₁" => Paths.used v

variable {M : ℕ} {A : Finset B}

def partTime (D : B → Bin n) (A : Finset B) (τ : ℝ) := ∑ i ∈ A, duration (D i).indices τ

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem partTime.full [Fintype B] (hp : fills S D) (τ : ℝ) :
    partTime D univ τ = duration S τ := hp.duration τ

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem partTime.le_full [Fintype B] (hp : fills S D) (A : Finset B) {τ : ℝ} (hτ : 0 ≤ τ) :
    partTime D A τ ≤ duration S τ :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    (by unfold duration dt; positivity : 0 ≤ duration (D i).indices τ)).trans_eq (hp.duration τ)

variable (p : Paths (display e I F c S D T L) u m v)
include p

theorem visitedBy_part [Fintype B] [Fintype J] (hA : ∀ i ∉ A, visitedBy E₁ i = ∅)
    (hw : Group.width F M)
    (hp : fills S D) (hs : ∀ i, Straight (D i))
    (hk : (moving F c D Φ).card ≤ K) {τ H : ℝ} (hτ : 0 ≤ τ) (hH : 0 ≤ H)
    (hcap : ∀ i, (2:ℝ)^K * duration (D i).indices τ ≤ 2*H) :
    visitTime D (visitedBy E₁) τ ≤
      Fintype.card ι * partTime D A τ + M * (K * (2*H/2^K)) := by
  have h₀ (i : B) : 0 ≤ duration (D i).indices τ := by unfold duration dt; positivity
  have h₁ (i : B) :
      ((visitedBy E₁ i).card:ℝ) * duration (D i).indices τ ≤
        Fintype.card ι * (if i ∈ A then duration (D i).indices τ else 0) + M * costBin F c (D i) Φ τ := by
    have ha : 0 ≤ (if i ∈ A then duration (D i).indices τ else 0) := by
      split
      · exact h₀ i
      exact le_rfl
    unfold costBin
    by_cases hh : stays F c (D i) Φ
    · rw [ite_eq_left hh,mul_zero,add_zero]
      by_cases hm : i ∈ A
      · rw [ite_eq_left hm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (visitedBy_still p hp.1 (hs i) hh)) (h₀ i)
      rw [hA i hm,card_empty,Nat.cast_zero,zero_mul,ite_eq_right hm,mul_zero]
    rw [ite_eq_right hh]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (visitedBy_width E₁ hw i)) (h₀ i)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ha))
  refine (sum_le_sum (s := univ) fun i _ => h₁ i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (costs F c D Φ hk hH hcap) (Nat.cast_nonneg _))

end AH.Census.Group
