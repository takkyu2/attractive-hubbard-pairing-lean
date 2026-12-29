module

public import Pairing.GateVariation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Gauge gradients on a time matrix, with singular trace identity -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {n : ℕ} {X : Type} (x y : Fin n → X) (a b c : Fin n → ℝ) (q : X → ℝ)

def grad (i : Fin n) := b i * (q (x i) - q (y i))

theorem intertwine :
    bareMatrix x y * diagonal (q ∘ y) = diagonal (q ∘ x) * bareMatrix x y := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,bareMatrix,Matrix.of_apply]
  by_cases h : x i = y j <;> simp [h,mul_comm]

theorem grad_eq :
    diagonal (grad x y b q) * bareMatrix x y =
      pencil (bareMatrix x y) a b * diagonal (q ∘ y) -
        diagonal (q ∘ y) * pencil (bareMatrix x y) a b := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    pencil,Matrix.of_apply,grad,Function.comp_apply,bareMatrix,Matrix.one_apply]
  by_cases e : i = j
  · subst j
    by_cases h : x i = y i <;> simp [h] <;> ring
  by_cases h : x i = y j <;> simp [e,h]; ring

theorem derivative_shift (A Q : SqR (Fin n)) :
    (A.adjugate * (A * Q - Q * A)).trace = 0 := by
  rw [Matrix.mul_sub,← mul_assoc,adjugate_mul,trace_sub,← mul_assoc,
    Matrix.trace_mul_cycle A.adjugate Q A,mul_adjugate,sub_self]

theorem gauge_det :
    ((pencil (bareMatrix x y) a b).adjugate *
      (diagonal (grad x y b q) * bareMatrix x y)).trace = 0 := by
  rw [grad_eq x y a,derivative_shift]

theorem zero_current (hz : (pencil (bareMatrix x y) a b).det ≠ 0) :
    current (bareMatrix x y) a b (grad x y b q) = 0 := by
  let A := pencil (bareMatrix x y) a b
  let Q := diagonal (q ∘ y)
  rw [current_eq,green,← Matrix.mul_assoc,trace_mul_comm,grad_eq x y a]
  change (A⁻¹ * (A*Q-Q*A)).trace = 0
  rw [Matrix.mul_sub,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz),
    trace_sub,← mul_assoc,Matrix.trace_mul_cycle A⁻¹ Q A,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),sub_self]

theorem gradient_response (hz : (pencil (bareMatrix x y) a b).det ≠ 0) :
    tangent (bareMatrix x y) a b (grad x y b q) =
      green (bareMatrix x y) a b * diagonal (q ∘ y) -
        diagonal (q ∘ x) * green (bareMatrix x y) a b := by
  let A := pencil (bareMatrix x y) a b
  let K := bareMatrix x y
  let Q := diagonal (q ∘ y)
  have h : A⁻¹ * (A*Q-Q*A) * A⁻¹ = Q*A⁻¹-A⁻¹*Q := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz),one_mul,
      ← mul_assoc A⁻¹ Q,Matrix.mul_assoc (A⁻¹*Q),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),mul_one]
  unfold tangent green
  rw [← Matrix.mul_assoc _ _ (A⁻¹),Matrix.mul_assoc (K*A⁻¹),grad_eq x y a,
    Matrix.mul_assoc K,Matrix.mul_assoc K,h,Matrix.mul_sub,neg_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,intertwine,Matrix.mul_assoc (diagonal _)]

theorem seam_identity (hz : (pencil (bareMatrix x y) a b).det ≠ 0) (i j : Fin n) :
    tangent (bareMatrix x y) a b c i j -
      (q (y j) - q (x i)) * green (bareMatrix x y) a b i j =
    -∑ m, green (bareMatrix x y) a b i m * (c m - grad x y b q m) *
      green (bareMatrix x y) a b m j := by
  have he := congrArg (fun A : SqR (Fin n) => A i j) (gradient_response x y a b q hz)
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply] at he
  have h : (q (y j) - q (x i)) * green (bareMatrix x y) a b i j =
      tangent (bareMatrix x y) a b (grad x y b q) i j := by rw [he]; ring
  rw [h,tangent_entry,tangent_entry]
  simp_rw [mul_sub,sub_mul,sum_sub_distrib]
  abel

theorem seam_bound (hz : (pencil (bareMatrix x y) a b).det ≠ 0) (i j : Fin n) :
    |tangent (bareMatrix x y) a b c i j -
      (q (y j) - q (x i)) * green (bareMatrix x y) a b i j| ≤
     ∑ m, |green (bareMatrix x y) a b i m| * |c m - grad x y b q m| *
      |green (bareMatrix x y) a b m j| := by
  rw [seam_identity x y a b c q hz,abs_neg]
  simpa only [abs_mul] using
    abs_sum_le_sum_abs (fun m => green (bareMatrix x y) a b i m *
      (c m - grad x y b q m) * green (bareMatrix x y) a b m j) univ

end AH.Wick
