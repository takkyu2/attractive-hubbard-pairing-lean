module

public import Pairing.ExternalCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided estimates for a product interrupted by a derivative -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q M : SqR ι} {l r : ι → ℝ}

def collect (r : ι → ℝ) (Q : SqR ι) (i : ι) := ∑ j, r j * Q j i

theorem collect_mul (r : ι → ℝ) (Q M : SqR ι) :
    collect r (Q*M) = collect (collect r Q) M := by
  funext i
  simp only [collect,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem tension_end (l r : ι → ℝ) (Q M : SqR ι) :
    tension l r (Q*M) = tension l (collect r Q) M := by
  change (∑ j, l j * collect r (Q*M) j) = _
  rw [collect_mul]
  rfl

theorem tension_add (l r : ι → ℝ) (Q M : SqR ι) :
    tension l r (Q+M) = tension l r Q + tension l r M := by
  simp only [tension,Matrix.add_apply,mul_add,sum_add_distrib]

theorem tension_right (l : ι → ℝ) (R : κ → ι → ℝ) (Q : SqR ι) :
    tension l (fun i => ∑ z, R z i) Q = ∑ z, tension l (R z) Q := by
  unfold tension
  rw [sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [Finset.sum_mul]
  rw [← Finset.mul_sum,sum_comm]

theorem tension_left (L : κ → ι → ℝ) (r : ι → ℝ) (Q : SqR ι) :
    tension (fun i => ∑ z, L z i) r Q = ∑ z, tension (L z) r Q := by
  simp only [tension,Finset.sum_mul]
  rw [sum_comm]

theorem through_line (hl : ∀ i, 0 ≤ l i) (hq : Controls Q Q)
    {K c : ℝ} (hc : 0 ≤ c) {R : κ → ι → ℝ} {P : κ → ℝ}
    (h : ∀ v, collect (collect r Q) M v ≤ K * ∑ z, P z * R z v) :
    tension l r (Q * (c • M) * Q) ≤
      c * (K * ∑ z, P z * tension l (R z) Q) := by
  rw [tension_end,collect_mul]
  let f := fun v => ∑ z, c*(K*P z)*R z v
  have he (v : ι) : collect (collect r Q) (c • M) v ≤ f v := by
    simp only [collect,f,Matrix.smul_apply,smul_eq_mul,mul_left_comm (∑ i, r i * Q i _)
      c,← Finset.mul_sum,mul_assoc]
    simpa only [collect,Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (h v) hc
  trans tension l f Q
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j) (hq.pos _ _)) (hl _)
  rw [show f = fun v => ∑ z, c*(K*P z)*R z v from rfl,
    tension_right l (fun z v => c*(K*P z)*R z v),Finset.mul_sum,Finset.mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun z _ => ?_
  simp only [tension,Finset.mul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem total_tension {L : Matrix ι κ ℝ} {R : Matrix κ ι ℝ} {p : ℝ}
    (h : ∀ x y, tension (fun i => L i y) (R x) Q ≤ p) :
    tension (Flux.left L) (Flux.right R) Q ≤ (Fintype.card κ:ℝ)^2 * p := by
  unfold Flux.left Flux.right
  rw [tension_right _ (fun z i => R z i)]
  refine le_trans ?_ (le_of_eq (show ∑ _x : κ, ∑ _y : κ, p = (Fintype.card κ:ℝ)^2 * p by
    rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]; ring))
  refine sum_le_sum fun x _ => ?_
  rw [tension_left (fun y i => L i y)]
  exact sum_le_sum fun y _ => h x y

end AH.Wick.Patch
