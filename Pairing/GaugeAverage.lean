module

public import Pairing.GaugeMoment
public import Pairing.Translation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A common spatial average of the two endpoints of a pair function -/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace AH.Block
open GibbsTrace

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem potential_add (v w : X → ℝ) : potential (v+w) = potential v + potential w := by
  funext a
  have h (b : Bool) (i : X) : (if b then v i + w i else 0) =
      (if b then v i else 0) + (if b then w i else 0) := by cases b <;> simp
  simp only [potential,charge,Pi.add_apply,h,sum_add_distrib]
  ring

set_option maxHeartbeats 450000 in
theorem moment_insert (A : Op X) (ha : A.IsSymm) (v : X → ℝ)
    (x y : Y → X) {r k q : ℝ} (hr : 0 < r) (hk : 1 ≤ k)
    (hf : ∀ i, 2*(v (x i)-v (y i)) = q)
    (hx : (exp A * (count x * count x)).trace ≤ r^2 * (exp A).trace)
    (hy : (exp A * (count y * count y)).trace ≤ r^2 * (exp A).trace)
    (hp : (exp (symmPart (gauge (potential (v+v)) A))).trace ≤ k*(exp A).trace) :
    (∑ i, (exp A * pair (x i) (y i)).trace) ≤ Real.exp q * (r*k*(exp A).trace) := by
  let B := exp ((1/2:ℝ) • A)
  let p := potential v
  let T := gauge p B
  have hb : B.IsSymm := (ha.smul (1/2:ℝ)).exp
  have hb2 : B*B = exp A := exp_half A
  have he : (gauge (p+p) B * (gauge (p+p) B)ᵀ).trace ≤ k * (B*B).trace := by
    rw [hb2]
    apply le_trans _ hp
    rw [potential_add]
    unfold B
    rw [← gauge_exp, gauge_scale]
    simpa only [p,transpose_smul,symmPart] using split_exp ((1/2:ℝ) • gauge (p+p) A)
  have hx' := endpoint hb (count_symm x) (count_shift x p) hr hk (by rw [hb2]; exact hx) he
  have hy' := endpoint' hb (count_symm y) (count_shift y p) hr hk (by rw [hb2]; exact hy) he
  have hi (i : Y) : (exp A * pair (x i) (y i)).trace =
      Real.exp q * (T * T * pair (x i) (y i)).trace := by
    rw [(shift_pair v (x i) (y i)).exp_insert,hf, gauge_exp,← hb2,gauge_mul]
  simp only [hi,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := sum_le_sum (s := univ) fun i _ => pair_split T (x i) (y i)
  rw [← Finset.mul_sum,sum_add_distrib] at h
  conv_rhs at h => rw [← trace_sum,← trace_sum,← Matrix.mul_sum,← Matrix.mul_sum]
  change 2 * (∑ i, (T * T * pair (x i) (y i)).trace) ≤
    (Tᵀ*T*count x).trace + (T*Tᵀ*count y).trace at h
  change (Tᵀ*T*count x).trace ≤ _ at hx'
  change (T*Tᵀ*count y).trace ≤ _ at hy'
  rw [hb2] at hx' hy'
  linarith only [h,hx',hy']

variable {I : Type} [AddCommGroup X] [Fintype I] [Nonempty Y]
  (δ : I → X) (t U μ β : ℝ)

theorem average_gauge (v : X → ℝ) (x y : X) (e : Y → X) {p k q : ℝ}
    (hp : 0 < p) (hk : 1 ≤ k)
    (hf : ∀ i, 2*(v (x+e i)-v (y+e i)) = q)
    (hm : ∀ z, avg δ t U μ β (count (fun i => z+e i) * count (fun i => z+e i)) ≤
      (p * Fintype.card Y)^2)
    (hg : total (electric δ t U μ (boosted δ (v+v))) β ≤ k*Z δ t U μ β) :
    G δ t U μ β x y ≤ Real.exp q * (p*k) := by
  have hz := Z_pos δ t U μ β
  have he (z : X) := (div_le_iff₀ hz).mp (hm z)
  have h := moment_insert _ ((H_symm δ t U μ).smul (-β)) v (fun i => x+e i) (fun i => y+e i)
    (by positivity : 0 < p * Fintype.card Y) hk hf (he x) (he y)
    (by rw [tilted_eq]; exact hg)
  have hi (i : Y) :
      (heat δ t U μ β * pair (x+e i) (y+e i)).trace = G δ t U μ β x y * Z δ t U μ β := by
    rw [add_comm x,add_comm y,← G_shift δ t U μ β (e i) x y,G,avg,div_mul_cancel₀ _ hz.ne']
  change (∑ i, (heat δ t U μ β * pair (x+e i) (y+e i)).trace) ≤
    Real.exp q * (p * Fintype.card Y * k * Z δ t U μ β) at h
  rw [show (∑ i, (heat δ t U μ β * pair (x+e i) (y+e i)).trace) = _ from
    sum_congr rfl (fun i _ => hi i),sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card Y:ℝ))
  linarith only [h]

end AH.Block
