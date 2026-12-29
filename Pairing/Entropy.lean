module

public import Pairing.Domain
public import Pairing.EntropyBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # An entropy inequality in the original electronic Gibbs state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Walk Spectral

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) {t U ν β : ℝ}
local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "V" => (Fintype.card X:ℝ)
local notation "A" => H δ t U m
local notation "n" => density δ t U m β

theorem entropy_ineq {B : Op X} (hB : B.IsSymm) (hb : 0 < β) (τ : ℝ) :
    β * ev B β B - β * pot B β ≤ logZ δ τ 1 + ev B β (reference δ τ 1 τ) := by
  have hc : (orderSign X)ᵀ * orderSign X = 1 := by rw [order_t,order_sq]
  have h := compress (hB.smul β) (ref_symm δ τ 1 τ) zero_lt_one hc
  have eg : Gibbs (β • B) 1 = Gibbs B β := by simp [Gibbs,total,thermal,smul_smul]
  have ep : pot (β • B) 1 = β * pot B β := by
    simp only [pot,total,thermal,smul_smul,neg_mul,one_mul,div_one]
    field_simp
  have eh : pot (refHam δ τ 1 τ) 1 = -logZ δ τ 1 := by simp [pot,logZ]
  rw [eh,order_t,← reorder_eq,← reorder_reference,reorder_twice,ev_sub,ev_smul,ep] at h
  simp only [ev,eg] at h ⊢
  linarith only [h]

omit [AddCommGroup X] in
theorem double_le_half (B : Op X) (hb : B.IsSymm) (β : ℝ) :
    ev B β (double X) ≤ ev B β (N X) / 2 := by
  have h : 0 ≤ ev B β (defects X) := by
    rw [defects,ev_sum]
    exact sum_nonneg fun x _ => by simpa only [mismatch_t,mismatch_sq] using ev_square hb β (mismatch x)
  rw [defects_eq,ev_sub,ev_add] at h
  linarith only [h]

variable (hs : Simple δ) (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (w : Window t U ν β)
include hs hd w

theorem singles_cost : ev A β (defects X) ≤ ν * ev A β (N X) := by
  have ht := w.ht
  have hu := w.hU
  have hv := w.hν
  have he : hopConst d * (t/U) ≤ ν := by
    have hd' : hopConst d ≤ 304 := by rcases hd with h|h <;> norm_num [h,hopConst]
    linarith only [w.small,hv,mul_le_mul_of_nonneg_right hd' (div_nonneg ht.le hu.le)]
  have h2 : (hopConst d * (t/U))^2 ≤ ν :=
    (pow_le_pow_left₀ (mul_nonneg (hopConst_pos _).le (by positivity)) he 2).trans
      (by nlinarith only [w.tiny,hv])
  have h := sum_le_sum (s := univ) fun x _ =>
    (mismatch_density δ hs.nz (w.cold hd) x).trans
      (mul_le_mul_of_nonneg_right h2 (density_pos ..).le)
  rw [sum_const,card_univ,nsmul_eq_mul,density,avg_ev,← avg_sum,← defects,avg_ev] at h
  have hV : 0 < V := by positivity
  field_simp at h
  linarith only [h]

theorem reference_cost : ev A β (reference δ (1/ν) 1 (1/ν)) ≤
    1/ν * ev A β (pairK δ) + 3/2 * ev A β (N X) := by
  have hv := w.hν
  have he : ev A β (∑ x, ∑ i, pairGrad x (x+δ i)) ≤ ev A β (pairK δ) := by
    simp only [pairK,ev_sum,← avg_ev]
    exact sum_le_sum fun x _ => sum_le_sum fun i _ => pairGrad_le ..
  have ho := mul_le_mul_of_nonneg_left (singles_cost δ hs hd w) (by positivity : 0 ≤ 1/ν)
  rw [← mul_assoc,one_div,inv_mul_cancel₀ hv.ne',one_mul] at ho
  simp only [reference,ev_add,ev_smul,one_mul]
  rw [one_div]
  linarith only [double_le_half A (H_symm ..) β,ho,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ν⁻¹)]

end AH
