module

public import Pairing.WalkMean
import Mathlib.Tactic.Positivity

/-! # A distinct nonnegative test for each labelled free walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I ι ρ B : Type} [AddCommGroup X] {δ : I → X}
  {D : B → Bin n} {x : ι → X}

variable [Fintype I] {τ u : ℝ} {S : Finset (Coord n)}

variable [Fintype B] {P : Word B I → ℝ} {a b : X}

def bridgeWord (D : B → Bin n) (δ : I → X) (τ : ℝ) (a b : X) (P : Word B I → ℝ) :=
  ∑ s, (if afterAll δ a s = b then P s else 0) * wordMass D τ s

theorem bridge_nn (hτ : 0 ≤ τ) (hp : ∀ s, 0 ≤ P s) : 0 ≤ bridgeWord D δ τ a b P :=
  sum_nonneg fun _ _ => mul_nonneg (by split; exact hp _; exact le_rfl) (word_nn hτ)

theorem bridge_total [Fintype X] :
    ∑ b, bridgeWord D δ τ a b P = ∑ s, P s * wordMass D τ s := by
  unfold bridgeWord
  rw [sum_comm]
  simp only [← sum_mul,sum_ite_eq,mem_univ,ite_true]

variable [Fintype ι] {y : ι → X}

theorem bridge_product (P : ι → Word B I → ℝ) :
    bridgeSum D δ τ x y (fun s => ∏ j, P j (s j)) =
      ∏ j, bridgeWord D δ τ (x j) (y j) (P j) := by
  unfold bridgeSum bridgeWord
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib]
  by_cases h : ∀ j, afterAll δ (x j) (s j) = y j
  · rw [ite_eq_left h]
    simp only [h,ite_true,fleet]
  obtain ⟨j,hj⟩ := not_forall.mp h
  have he : (∏ i, if afterAll δ (x i) (s i) = y i then P i (s i) else 0) = 0 :=
    prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [he,ite_eq_right h,zero_mul,zero_mul]

end AH.Census.Group
