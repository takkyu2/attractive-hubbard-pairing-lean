module

public import Pairing.MaskEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pinned partition functions, with the original fermionic signs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire
open GibbsTrace

section Comparison
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A P Q L : SqR ι}

def subZ (A P : SqR ι) (β : ℝ) := (thermal (P*A*P) β * P).trace

omit [DecidableEq ι] in
theorem compression_symm (hA : A.IsSymm) (hp : P.IsSymm) : (P*A*P).IsSymm := by
  rw [IsSymm,transpose_mul,transpose_mul,hA.eq,hp.eq,mul_assoc]

omit [DecidableEq ι] in
theorem range_difference (hq : Q.IsSymm) (hq' : Q*Q = Q) {D : SqR ι}
    (hd : Dᵀ*D = P) (hp : D*P = D) (he : Q*D = D) :
    (Q-D*Dᵀ)ᵀ * (Q-D*Dᵀ) = Q-D*Dᵀ := by
  have he' := congrArg Matrix.transpose he
  rw [transpose_mul,hq.eq] at he'
  rw [transpose_sub,transpose_mul,transpose_transpose,hq.eq,Matrix.mul_sub,Matrix.sub_mul,hq',
    mul_assoc D Dᵀ Q,he',Matrix.sub_mul,← mul_assoc Q,he,
    mul_assoc D Dᵀ (D*Dᵀ),← mul_assoc Dᵀ D,hd,← mul_assoc,hp,sub_self,sub_zero]

omit [DecidableEq ι] in
theorem isometry_change (hp : P.IsSymm) (hq : Q.IsSymm) (hp' : P*P = P)
    (hl : Lᵀ*L*P = P) (he : Q*(L*P) = L*P) :
    (L*P)ᵀ*(Q*A*Q*(L*P)-L*P*(P*A*P)) = P*(Lᵀ*ad A L)*P := by
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul Q,hq.eq] at ht
  have hd : (L*P)ᵀ*(L*P) = P := by
    rw [transpose_mul,hp.eq, mul_assoc,← mul_assoc Lᵀ,hl,hp']
  have hlt : P*(Lᵀ*L) = P := by
    have e := congrArg Matrix.transpose hl
    rwa [transpose_mul,transpose_mul,transpose_transpose,hp.eq] at e
  rw [Matrix.mul_sub,mul_assoc (Q*A),he,← mul_assoc _ (L*P) (P*A*P),hd,
    ← mul_assoc P (P*A),← mul_assoc P P,hp',← mul_assoc _ (Q*A),← mul_assoc _ Q,ht,
    ad,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,← mul_assoc Lᵀ L,← mul_assoc P (Lᵀ*L),hlt,
    transpose_mul,hp.eq]
  simp only [mul_assoc]

theorem subZ_compare (hA : A.IsSymm) (hp : P.IsSymm) (hq : Q.IsSymm)
    (hp' : P*P = P) (hq' : Q*Q = Q) (hl : Lᵀ*L*P = P) (he : Q*(L*P) = L*P)
    {μ : ℝ} (hm : P*(Lᵀ*ad A L)*P = μ • P) (β : ℝ) :
    subZ A P β ≤ Real.exp (β*μ) * subZ A Q β := by
  have hd : (L*P)ᵀ*(L*P) = P := by
    rw [transpose_mul,hp.eq,mul_assoc,← mul_assoc Lᵀ,hl,hp']
  have ht := thermal_change (compression_symm hA hp).eq (compression_symm hA hq).eq (L*P) β μ
  rw [hd,isometry_change hp hq hp' hl he,hm,Matrix.mul_smul,trace_smul,smul_eq_mul] at ht
  have hr := thermal_square ((compression_symm hA hq).smul (-β)) (Q-L*P*(L*P)ᵀ)
  rw [range_difference hq hq' hd (by rw [mul_assoc,hp']) he,Matrix.mul_sub,trace_sub] at hr
  have hd' : (thermal (Q*A*Q) β * (L*P*(L*P)ᵀ)).trace ≤ subZ A Q β := sub_nonneg.mp hr
  apply le_trans _ (mul_le_mul_of_nonneg_left hd' (Real.exp_pos _).le)
  unfold subZ
  linarith only [ht]
end Comparison

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}
  (hs : Simple δ) (t U μ β : ℝ)

include hs
theorem subZ_bound (M : Sites X) :
    subZ (H δ t U μ) (mask M) β ≤ Real.exp (β*μ*M.card) * Z δ t U μ β := by
  induction M using Finset.induction_on with
  | empty =>
    simp only [subZ,mask_empty,one_mul,mul_one,card_empty,Nat.cast_zero,mul_zero,
      Real.exp_zero]
    exact le_rfl
  | @insert p M hp ih =>
    rcases p with ⟨x,s⟩
    have hm := mem_insert_self (x,s) M
    have he : (lower s x)ᵀ * lower s x * mask (insert (x,s) M) = mask (insert (x,s) M) := by
      rw [lower_sq,pin_sing hm]
    have h := subZ_compare (H_symm δ t U μ) (mask_symm _) (mask_symm _) (mask_sq _) (mask_sq _)
      he (mask_after M s x hp) (compressed_ad hs t U μ hm) β
    apply h.trans
    rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ (β*μ),
      Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

end AH.Wire
