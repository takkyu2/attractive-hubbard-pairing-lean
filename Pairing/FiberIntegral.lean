module

public import Pairing.Dominance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating the absolute value of a determinant over separate endpoint variables -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Fiber
open GibbsTrace

variable {ι Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {n : ℕ}
  (K : ι → ι → Ω → Ξ → ℝ)

def mass (i j : ι) := ∑ s, ∑ t, |K i j s t|

def tested (u v : Fin n → ι) (x : Fin n → Ω) (y : Fin n → Ξ) : SqR (Fin n) :=
  Matrix.of fun i j => K (u i) (v j) (x i) (y j)

def volume (u v : Fin n → ι) :=
  ∑ x, ∑ y, |(tested K u v x y).det|

theorem mass_nn (i j : ι) : 0 ≤ mass K i j := by unfold mass; positivity

theorem nonneg (u v : Fin n → ι) : 0 ≤ volume K u v := by unfold volume; positivity

theorem det_perm (A : SqR (Fin n)) (σ : Equiv.Perm (Fin n)) :
    |(A.submatrix id σ).det| = |A.det| := by
  rw [Matrix.det_permute',abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem permute (u v : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    volume K u (v ∘ σ) = volume K u v := by
  unfold volume
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl Ξ))]
  refine sum_congr rfl fun y _ => ?_
  exact det_perm (tested K u v x y) σ

variable (u v : Fin (n+1) → ι) (i j : Fin (n+1))

def summand (A : SqR (Fin (n+1))) :=
  (-1:ℝ)^(i.val+j.val) * A i j * (A.submatrix i.succAbove j.succAbove).det

theorem integrate_term :
    (∑ x, ∑ y, |summand i j (tested K u v x y)|) =
      mass K (u i) (v j) * volume K (u ∘ i.succAbove) (v ∘ j.succAbove) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Ω) i),Fintype.sum_prod_type,mass,
    Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  simp_rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Ξ) j),Fintype.sum_prod_type]
  rw [sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [volume,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [summand,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Fin.insertNthEquiv_apply,tested,Matrix.of_apply,Fin.insertNth_apply_same]
  congr 3
  ext k l
  simp [Fin.insertNth_apply_succAbove]

def cost (j : Fin (n+1)) :=
  mass K (u i) (v j) * volume K (u ∘ i.succAbove) (v ∘ j.succAbove)

theorem expand_upper : volume K u v ≤ ∑ j, cost K u v i j := by
  simp_rw [cost,← integrate_term]
  rw [sum_comm]
  unfold volume
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [Matrix.det_succ_row _ i]
  exact abs_sum_le_sum_abs ..

theorem expand_lower :
    cost K u v i i ≤ volume K u v + ∑ j ∈ univ.erase i, cost K u v i j := by
  simp_rw [cost,← integrate_term]
  rw [sum_comm (s := univ.erase i),volume,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s := univ.erase i),← sum_add_distrib]
  apply sum_le_sum
  intro y _
  let A := tested K u v x y
  have he : summand i i A = A.det - ∑ j ∈ univ.erase i, summand i j A := by
    rw [eq_sub_iff_add_eq,add_comm,Matrix.det_succ_row _ i]
    exact sum_erase_add _ _ (mem_univ _)
  change |summand i i A| ≤ _
  rw [he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

end AH.Fiber
