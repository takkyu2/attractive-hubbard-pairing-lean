module

public import Pairing.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-dimensional compression and pure-state trial principles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace

namespace AH.GibbsTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Nonempty ι] in
theorem ev_compression {B : SqR κ} (hb : B.IsSymm) (β : ℝ)
    {C : Matrix κ ι ℝ} (hc : Cᵀ*C = 1) : ev B β (C*Cᵀ) ≤ 1 := by
  have h := ev_square hb β (1 - C*Cᵀ)
  rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose,Matrix.sub_mul,one_mul,
    Matrix.mul_sub,mul_one,Matrix.mul_assoc C Cᵀ,← Matrix.mul_assoc Cᵀ,hc,Matrix.one_mul,sub_self,sub_zero,ev_sub,
    ev_one hb] at h
  exact sub_nonneg.mp h

theorem compress {A : SqR ι} {B : SqR κ} (ha : A.IsSymm) (hb : B.IsSymm)
    {β : ℝ} (hβ : 0 < β) {C : Matrix κ ι ℝ} (hc : Cᵀ*C = 1) :
    pot B β - pot A β ≤ ev A β (Cᵀ*B*C - A) := by
  have h := Gibbs_change ha.eq hb.eq C hβ (pot B β - pot A β)
  rw [hc,sub_add_cancel,sub_self,mul_zero,Real.exp_zero,one_mul,mul_one,
    Gibbs_trace ha.eq,mul_one,Matrix.mul_sub,← Matrix.mul_assoc Cᵀ B,← Matrix.mul_assoc Cᵀ C,
    hc,Matrix.one_mul,← ev,← ev] at h
  exact le_of_mul_le_mul_left (by linarith only [h,ev_compression hb β hc]) hβ

omit [Nonempty ι] in
theorem pot_zero (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ) :
    pot (0 : SqR ι) β = -Real.log (Fintype.card ι) / β := by
  simp [pot,total,thermal]

theorem unit_gibbs (β : ℝ) : Gibbs (0 : SqR Unit) β = 1 := by
  simp [Gibbs,thermal,total]

theorem pure_trial {A : SqR ι} (ha : A.IsSymm)
    {β : ℝ} (hβ : 0 < β) {C : Matrix ι Unit ℝ} (hc : Cᵀ*C = 1) :
    pot A β ≤ (Cᵀ*A*C).trace := by
  have h := compress (show IsSymm (0 : SqR Unit) by simp [IsSymm]) ha hβ hc
  simpa [pot_zero,ev,unit_gibbs] using h

theorem entropy_dim {A : SqR ι} (ha : A.IsSymm) {β : ℝ} (hβ : 0 < β) :
    ev A β A ≤ pot A β + Real.log (Fintype.card ι) / β := by
  have h := pot_comparison ha.eq (show (0 : SqR ι)ᵀ = 0 from transpose_zero) hβ
  rw [pot_zero,zero_sub,mul_neg,trace_neg,← ev,neg_div] at h
  linarith

end AH.GibbsTrace

namespace AH
open GibbsTrace
variable {X I : Type} [Fintype X]

def vac (X : Type) : Fock X := (fun _ => false, fun _ => false)

def ground (X : Type) := Matrix.of fun i (_ : Unit) => if i = vac X then (1:ℝ) else 0

theorem ground_unit (X : Type) [Fintype X] :
    (ground X)ᵀ * ground X = 1 := by
  ext i j
  simp [Matrix.mul_apply,ground]

theorem occ_vac (s : Bool) (x : X) : num s x * ground X = 0 := by
  ext ⟨p,q⟩ j
  simp only [Matrix.mul_apply,ground, of_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ite_true, Matrix.zero_apply]
  cases s <;> simp [num_up,num_down,occ,vac,diagonal_apply] <;> rintro rfl h <;> contradiction

theorem c_vac (s : Bool) (x : X) : c s x * ground X = 0 := by
  have h := congrArg (fun M : Matrix (Fock X) Unit ℝ => c s x * M) (occ_vac s x)
  simpa only [← Matrix.mul_assoc,c_n,Matrix.mul_zero] using h

variable [AddCommGroup X] [Fintype I] (δ : I → X)

theorem H_vac (t U μ : ℝ) : H δ t U μ * ground X = 0 := by
  simp only [H,kinetic,hop,N,double,Matrix.sub_mul,Matrix.smul_mul,Matrix.sum_mul,
    Matrix.add_mul, Matrix.mul_assoc, c_vac, occ_vac, Matrix.mul_zero,add_zero,sum_const_zero,smul_zero,
    sub_zero]

theorem pot_vac (t U μ : ℝ) {β : ℝ} (hβ : 0 < β) : pot (H δ t U μ) β ≤ 0 := by
  have h := pure_trial (H_symm δ t U μ) hβ (ground_unit X)
  rwa [Matrix.mul_assoc,H_vac,Matrix.mul_zero,trace_zero] at h

theorem entropy_fock (X : Type) [Fintype X] :
    Real.log (Fintype.card (Fock X)) = Fintype.card X * Real.log 4 := by
  simp only [Fock,Bits,Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    ← mul_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
  norm_num

theorem internal_energy (t U μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ev (H δ t U μ) β (H δ t U μ) ≤ Fintype.card X * Real.log 4 / β := by
  have h := entropy_dim (H_symm δ t U μ) hβ
  rw [entropy_fock] at h
  exact h.trans (add_le_of_nonpos_left (pot_vac δ t U μ hβ))

end AH
