module

public import Pairing.Ket
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Preparing a paired state by a single reflection, fixing the defect sectors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed

variable {Y : Type} [Fintype Y] {v : Ket Y} {W : Op Y}

theorem paired_zero : Paired (ground Y) := by
  intro y
  rw [mismatch_expand false,Matrix.sub_mul,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,
    occ_vac,occ_vac,Matrix.mul_zero,add_zero,sub_zero]

structure Start (v : Ket Y) (W : Op Y) : Prop where
  orth : Wᵀ * W = 1
  sym : Wᵀ = W
  makes : W * ground Y = v
  odd : ∀ y, mismatch y * W = mismatch y

theorem Start.odd' (h : Start v W) (y : Y) : W * mismatch y = mismatch y := by
  have he := congrArg Matrix.transpose (h.odd y)
  rwa [transpose_mul,h.sym,mismatch_t] at he

theorem prepare (h : Paired v) (hv : mass v = 1) : ∃ W, Start v W := by
  let g := ground Y
  let u := g-v
  let B := u*uᵀ
  by_cases he : v = g
  · exact ⟨1,⟨by simp,transpose_one,by simp [he,g],fun _ => Matrix.mul_one _⟩⟩
  have hn : mass u ≠ 0 := by
    intro e
    rw [mass_sum] at e
    apply he
    ext a j
    cases j
    have hy := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (u a ()))).mp e a (mem_univ a)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)).symm
  have hs : Bᵀ = B := by unfold B; rw [transpose_mul,transpose_transpose]
  have hb : B*B = mass u • B := by
    unfold B
    rw [Matrix.mul_assoc,← Matrix.mul_assoc uᵀ,mass_mat,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have hd : uᵀ*g = (mass u/2) • (1 : Matrix Unit Unit ℝ) := by
    have hd' : vᵀ*g = gᵀ*v := by
      rw [← transpose_transpose (vᵀ*g),transpose_mul,transpose_transpose]
      ext i j; cases i; cases j; rfl
    have h₀ : gᵀ * g = 1 := ground_unit _
    have h₁ : vᵀ*v = 1 := by rw [mass_mat,hv,one_smul]
    have hm := mass_mat u
    unfold u at hm ⊢
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h₀,h₁,hd'] at hm
    rw [transpose_sub,Matrix.sub_mul,h₀,hd']
    calc
      _ = (1/2:ℝ) • ((1-gᵀ*v)-(gᵀ*v-1)) := by module
      _ = _ := by rw [hm,smul_smul]; congr 1; ring
  have ha : B*g = (mass u/2) • u := by
    unfold B
    rw [Matrix.mul_assoc,hd,Matrix.mul_smul,Matrix.mul_one]
  let r := 2/mass u
  have hr : r * (mass u/2) = 1 := by unfold r; field_simp
  have hr' : r * r * mass u = r + r := by unfold r; field_simp; ring
  have ht : (1-r • B)ᵀ = 1-r • B := by rw [transpose_sub,transpose_one,transpose_smul,hs]
  refine ⟨1-r • B,?_,ht,?_,?_⟩
  · rw [ht,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,hb,smul_smul,smul_smul,hr',add_smul]
    abel
  · change (1-r • B)*g = _
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,ha,smul_smul,hr,one_smul]
    exact sub_sub_cancel ..
  intro y
  have e : mismatch y*u = 0 := by
    unfold u g
    rw [Matrix.mul_sub,paired_zero y,h y,sub_zero]
  unfold B
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,e,Matrix.zero_mul,
    smul_zero,sub_zero]

end AH.Seed
