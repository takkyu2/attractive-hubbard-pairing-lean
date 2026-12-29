module

public import Pairing.Exchange
public import Pairing.BlockNumber
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# An endpoint insertion estimate retaining the dilute density

Average both endpoints over a common translation. The two Cauchy
inequalities below separate the unperturbed second moments of the
local pair count from the pressure cost at twice the gauge field.
-/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace AH.Block
open GibbsTrace

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gauge_comp (v w : ι → ℝ) (B : SqR ι) :
    gauge v (gauge w B) = gauge (v+w) B := by
  ext i j
  rw [gauge_apply,gauge_apply,gauge_apply,Pi.add_apply,Pi.add_apply,← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem gauge_zero (B : SqR ι) : gauge 0 B = B := by
  ext i j; simp [gauge_apply]

omit [DecidableEq ι] in
theorem balance {B D P : SqR ι} {r k : ℝ} (hb : B.IsSymm) (hp : P.IsSymm)
    (hr : 0 < r) (hk : 1 ≤ k) (hm : (B * B * (P*P)).trace ≤ r^2 * (B*B).trace)
    (hg : (D*Dᵀ).trace ≤ k * (B*B).trace) :
    (B*D*P).trace ≤ r * k * (B*B).trace := by
  have h := Board.schwarz (P*B) (r • D)
  rw [transpose_mul,hp.eq,hb.eq,transpose_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    trace_mul_comm Dᵀ] at h
  have e : (P*B*(B*P)).trace = (B*B*(P*P)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have e' : (P*B*D).trace = (B*D*P).trace := by rw [← trace_mul_cycle]
  rw [e,e'] at h
  have he : 0 ≤ (B*B).trace := by
    have h0 : 0 ≤ (Bᵀ*B).trace := by
      rw [trace_square]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rwa [hb.eq] at h0
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,hm,mul_le_mul_of_nonneg_left hg (sq_nonneg r),
    mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg r) he)]

theorem endpoint {B P : SqR ι} {v : ι → ℝ} {r k : ℝ} (hb : B.IsSymm) (hp : P.IsSymm)
    (hv : Shift v P 0) (hr : 0 < r) (hk : 1 ≤ k)
    (hm : (B*B*(P*P)).trace ≤ r^2 * (B*B).trace)
    (hg : (gauge (v+v) B * (gauge (v+v) B)ᵀ).trace ≤ k * (B*B).trace) :
    ((gauge v B)ᵀ * gauge v B * P).trace ≤ r * k * (B*B).trace := by
  rw [gauge_t,hb.eq,← gauge_trace v,gauge_mul,gauge_mul,gauge_comp,gauge_comp,
    add_neg_cancel,gauge_zero,hv.gauge_fixed]
  exact balance hb hp hr hk hm hg

theorem endpoint' {B P : SqR ι} {v : ι → ℝ} {r k : ℝ} (hb : B.IsSymm) (hp : P.IsSymm)
    (hv : Shift v P 0) (hr : 0 < r) (hk : 1 ≤ k)
    (hm : (B*B*(P*P)).trace ≤ r^2 * (B*B).trace)
    (hg : (gauge (v+v) B * (gauge (v+v) B)ᵀ).trace ≤ k * (B*B).trace) :
    (gauge v B * (gauge v B)ᵀ * P).trace ≤ r * k * (B*B).trace := by
  have he : Shift (-v) P 0 := by
    intro i j h
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,hv i j h,neg_zero]
  have e : gauge (-v) B = (gauge v B)ᵀ := by rw [gauge_t,hb.eq]
  rw [← e,← transpose_transpose (gauge v B),← e]
  apply endpoint hb hp he hr hk hm
  rw [← neg_add,show gauge (-(v+v)) B = (gauge (v+v) B)ᵀ by rw [gauge_t,hb.eq],
    transpose_transpose,trace_mul_comm]
  exact hg

end General

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem count_symm (f : Y → X) : (count f).IsSymm := by
  rw [count_eq]; exact diagonal_transpose _

theorem count_shift (f : Y → X) (v : Fock X → ℝ) : Shift v (count f) 0 := by
  rw [count_eq]; exact shift_diag v _

theorem pair_split (B : Op X) (x y : X) :
    2 * (B * B * pair x y).trace ≤
      (Bᵀ * B * pair x x).trace + (B * Bᵀ * pair y y).trace := by
  have h := Board.schwarz (B*(b x)ᵀ) (b y * B)
  simp only [transpose_mul,transpose_transpose] at h
  have e : (B * (b x)ᵀ * ((b y) * B)).trace = (B*B*pair x y).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [pair,Matrix.mul_assoc]
  rw [e] at h
  have e1 : (B * (b x)ᵀ * (b x * Bᵀ)).trace = (Bᵀ * B * pair x x).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]; simp only [pair,Matrix.mul_assoc]
  have e2 : (Bᵀ * (b y)ᵀ * (b y * B)).trace = (B * Bᵀ * pair y y).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]; simp only [pair,Matrix.mul_assoc]
  rwa [e1,e2] at h

end AH.Block
