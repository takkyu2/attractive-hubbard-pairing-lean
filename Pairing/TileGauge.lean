module

public import Pairing.ShearGauge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Gauge freedom for a regular basic matrix and a family of residual links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

variable {A R B D : SqR ι}

theorem shift_translate {f g q p : ι → ℝ} (h : shift A B f g = 0)
    (h' : shift A B q p = 0) :
    shift A 0 (q-f) (p-g) = 0 := by
  have he : shift A 0 (q-f) (p-g) = shift A B q p - shift A B f g := by
    ext i j
    simp only [Matrix.sub_apply,shift_apply,Pi.sub_apply,Matrix.zero_apply]
    ring
  rw [he,h,h',sub_zero]

theorem perturb (h : A.det ≠ 0) (R : SqR ι) (t : ℝ) :
    A + t • R = A * along (A⁻¹*R) t := by
  rw [along,Matrix.mul_add,mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mul]

theorem step_inverse {t : ℝ} (h : A.det ≠ 0) (hr : (A + (t : ℝ) • R).det ≠ 0) :
    (along (A⁻¹*R) t)⁻¹ = 1 - t • ((A+t • R)⁻¹ * R) := by
  have hh := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr)
  rw [Matrix.mul_add,Matrix.mul_smul] at hh
  rw [← eq_sub_of_add_eq hh,perturb h,Matrix.mul_inv_rev,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),mul_one]

theorem interior_trace (h : A.det ≠ 0)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, (A+t • R).det ≠ 0)
    {f g : ι → ℝ} (h₀ : shift A B f g = 0) (D : SqR ι) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ v : ι → ℝ,
      observe (A+R) D - ((∑ i, f i) - (∑ i, g i)) = ∑ i, v i ∧
      ∀ i (q p : ι → ℝ), shift A B q p = 0 →
        v i = ((A+t • R)⁻¹ * shift (A+R) D q p * (1 - t • ((A+t • R)⁻¹ * R))) i i := by
  let X := A⁻¹*R
  let Y := A⁻¹ * shift (A+R) D f g
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (along X t).det ≠ 0 := by
    have he := hr t ht
    rw [perturb h,det_mul] at he
    exact right_ne_zero_of_mul he
  obtain ⟨t,ht,he⟩ := mean X Y hs
  let Z := (along X t)⁻¹
  have hA : A+R = A*(1+X) := by simpa [along,X] using perturb h R 1
  have hn : (A+R).det ≠ 0 := by simpa using hr 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨t,ht,fun i => (Z*Y*Z) i i,?_,?_⟩
  · rw [shifted hn D f g,add_sub_cancel_left]
    change _ = (Z*Y*Z).trace
    rw [← he]
    unfold observe Y
    conv_lhs => arg 1; lhs; rw [hA,Matrix.mul_inv_rev]
    rw [Matrix.mul_assoc]
  intro i q p hk
  have he' : shift X Y (p-g) (p-g) = A⁻¹ * shift (A+R) D q p := by
    have hu := shift_mul A 0 (1+X) Y (q-f) (p-g) (p-g)
    have hv : A * Y = shift (A+R) D f g := by
      unfold Y
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mul]
    rw [shift_translate h₀ hk,Matrix.zero_mul,zero_add,zero_add,← hA,hv,
      show shift (A+R) (shift (A+R) D f g) (q-f) (p-g) = shift (A+R) D q p by
        ext u v; simp only [shift_apply,Pi.sub_apply]; ring] at hu
    rw [hu,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),one_mul]
    simp only [shift,Matrix.mul_add,Matrix.add_mul,one_mul,mul_one]
    abel
  have ht' := Set.Ioo_subset_Icc_self ht
  have hy : (A+t • R)⁻¹ = Z*A⁻¹ := by rw [perturb h,Matrix.mul_inv_rev]
  change (Z*Y*Z) i i = _
  rw [← step_inverse h (hr t ht'),hy,Matrix.mul_assoc Z A⁻¹,← he']
  exact cancel ht.1.ne' (hs t ht') Y (p-g) i

end AH.Wick.Flux
