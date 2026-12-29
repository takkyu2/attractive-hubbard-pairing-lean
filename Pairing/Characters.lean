module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Characters of a finite product of cycles -/

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Real
namespace AH.Spectral

abbrev Torus (I : Type) (n : ℕ) := I → ZMod n

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def axis (n : ℕ) (i : I) : Torus I n := fun j => if j = i then 1 else 0

def wave (k x : Torus I n) : ℂ := ZMod.stdAddChar (∑ i, k i * x i)

theorem wave_norm (k x : Torus I n) : ‖wave k x‖ = 1 := Circle.norm_coe _

theorem wave_symm (k x : Torus I n) : wave k x = wave x k := by
  simp only [wave,mul_comm]

@[simp] theorem wave_zero (k : Torus I n) : wave k 0 = 1 := by
  simp [wave]

@[simp] theorem wave_zero' (x : Torus I n) : wave 0 x = 1 := by
  rw [wave_symm,wave_zero]

theorem wave_add (k x y : Torus I n) : wave k (x+y) = wave k x * wave k y := by
  simp only [wave,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

theorem wave_conj (k x : Torus I n) : conj (wave k x) = wave k (-x) := by
  rw [← Complex.inv_eq_conj (wave_norm k x)]
  simp only [wave,Pi.neg_apply,mul_neg,sum_neg_distrib,AddChar.map_neg_eq_inv]

theorem wave_sub (k x y : Torus I n) : wave k (x-y) = wave k x * conj (wave k y) := by
  rw [wave_conj,sub_eq_add_neg,wave_add]

theorem wave_axis (k : Torus I n) (i : I) : wave k (axis n i) = ZMod.stdAddChar (k i) := by
  simp [wave,axis]

theorem wave_sum (k : Torus I n) : (∑ x, wave k x) =
    if k = 0 then (Fintype.card (Torus I n) : ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  have he : wave k (axis n i) ≠ 1 := by
    rw [wave_axis,← (ZMod.stdAddChar (N := n)).map_zero_eq_one]
    exact (ZMod.injective_stdAddChar.ne hi)
  have hs : wave k (axis n i) * ∑ x, wave k x = ∑ x, wave k x := by
    rw [Finset.mul_sum]
    simp only [← wave_add]
    exact Equiv.sum_comp (Equiv.addLeft _) _
  exact (mul_eq_zero.mp (show (wave k (axis n i)-1) * ∑ x, wave k x = 0 by
    rw [sub_mul,hs,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr he)

theorem orthogonal (x y : Torus I n) :
    (∑ k, wave k x * conj (wave k y)) =
      if x = y then (Fintype.card (Torus I n) : ℂ) else 0 := by
  simp only [← wave_sub,wave_symm _ (x-y),wave_sum,sub_eq_zero]

def ft (f : Torus I n → ℂ) (k : Torus I n) := ∑ x, f x * wave k x

theorem inversion (f : Torus I n → ℂ) (x : Torus I n) :
    ∑ k, ft f k * conj (wave k x) = (Fintype.card (Torus I n) : ℂ) * f x := by
  simp only [ft, Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,orthogonal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

theorem parseval (f : Torus I n → ℂ) :
    ∑ k, ‖ft f k‖^2 = (Fintype.card (Torus I n) : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,Complex.ofReal_mul,← Complex.mul_conj,
    Complex.ofReal_natCast]
  have e (k : Torus I n) :
      ft f k * conj (ft f k) = ∑ x, ft f k * conj (wave k x) * conj (f x) := by
    have he : conj (ft f k) = ∑ x, conj (f x) * conj (wave k x) := by
      simp only [ft,map_sum,map_mul]
    rw [he,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [sum_comm]
  simp only [← Finset.sum_mul,inversion]
  simp only [mul_assoc,Finset.mul_sum]

theorem ft_shift (f : Torus I n → ℂ) (z k : Torus I n) :
    ft (fun x => f (x+z)) k = ft f k * conj (wave k z) := by
  rw [ft,ft,Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
  intro x
  change f (x+z) * wave k x = f (x+z) * wave k (x+z) * conj (wave k z)
  rw [mul_assoc,← wave_sub,add_sub_cancel_right]

def dispersion (k : Torus I n) := ∑ i, ‖ZMod.stdAddChar (k i) - 1‖^2

theorem dispersion_nn (k : Torus I n) : 0 ≤ dispersion k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem dispersion_pos {k : Torus I n} (h : k ≠ 0) : 0 < dispersion k := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))⟩
  rw [← (ZMod.stdAddChar (N := n)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne hi

def dirichlet (f : Torus I n → ℂ) :=
  ∑ i, ∑ x, ‖f (x+axis n i) - f x‖^2

theorem ft_grad (f : Torus I n → ℂ) (k : Torus I n) (i : I) :
    ‖ft (fun x => f (x + axis n i) - f x) k‖^2 =
      ‖ft f k‖^2 * ‖ZMod.stdAddChar (k i) - 1‖^2 := by
  have e : ft (fun x => f (x+axis n i) - f x) k =
      ft (fun x => f (x+axis n i)) k - ft f k := by simp only [ft,sub_mul,sum_sub_distrib]
  rw [e,ft_shift,wave_axis,← mul_sub_one,← map_one (starRingEnd ℂ),← map_sub,
    norm_mul,RCLike.norm_conj,mul_pow,map_one]

theorem parseval_energy (f : Torus I n → ℂ) :
    ∑ k, ‖ft f k‖^2 * dispersion k =
      (Fintype.card (Torus I n) : ℝ) * dirichlet f := by
  simp only [dispersion, Finset.mul_sum, ← ft_grad]
  rw [sum_comm]
  simp only [parseval,dirichlet,Finset.mul_sum]

end AH.Spectral
