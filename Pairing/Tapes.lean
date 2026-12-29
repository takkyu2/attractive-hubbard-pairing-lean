module

public import Pairing.TraceError
public import Pairing.AbsoluteWire
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summed continuity estimates for replacing a simultaneous step by separate jumps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace Wire

section
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
  {F G : ℝ → Option α → SqR ι} {K : SqR ι} {H : α → SqR ι}

theorem tape_norm (h : HasDerivAt (fun u => F u none) K 0) (h₀ : F 0 none = 1)
    (hp : ∀ u a, F u (some a) = u • H a) :
    ∀ᶠ n in atTop, ∑ i, ‖F (dt n) i‖ ≤ 1 + ((‖K‖+1) + ∑ a, ‖H a‖) / (n:ℝ) := by
  filter_upwards [step_norm h h₀] with n hn
  rw [Fintype.sum_option,add_div,← add_assoc]
  refine add_le_add hn (le_of_eq ?_)
  simp only [hp,norm_smul,dt,Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ← Finset.mul_sum,div_eq_inv_mul]

omit [Nonempty ι] in
theorem record_error (hf : HasDerivAt (fun u => F u none) K 0) (hf₀ : F 0 none = 1)
    (hg : HasDerivAt (fun u => G u none) K 0) (hg₀ : G 0 none = 1)
    (he : ∀ u a, F u (some a) = G u (some a)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∑ a, ‖F (dt n) a - G (dt n) a‖) atTop (𝓝 0) := by
  have hh := ((first_order hf hf₀).sub (first_order hg hg₀)).norm
  simp only [Fintype.sum_option,he,sub_self,norm_zero,sum_const_zero,add_zero]
  simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (Nat.cast_nonneg _),sub_self,norm_zero] using hh
end

variable {n : ℕ} {X I W : Type} [Fintype X] (r : Wire.Pins n X W) (A B : Op X)

def framed (S : Mark X → Op X) (i : Coord n) (j : Mark X) :=
  if i = r.first then (if j = none then A else 0)
  else if i = r.last then (if j = none then B else 0)
  else S j

def allowance (c : ℝ) (k : Coord n) :=
  (1+c/(side n:ℝ)) * ((if k = r.first then 1+‖A‖ else 1) * (if k = r.last then 1+‖B‖ else 1))

variable {c : ℝ}

theorem allow_one (hc : 0 ≤ c) (k : Coord n) : 1 ≤ allowance r A B c k := by
  unfold allowance
  have he : 1 ≤ 1+c/(side n:ℝ) := le_add_of_nonneg_right (by positivity)
  refine one_le_mul_of_one_le_of_one_le he (one_le_mul_of_one_le_of_one_le ?_ ?_)
  all_goals split <;> simp

theorem allow_prod (hc : 0 ≤ c) :
    ∏ i, allowance r A B c i ≤ Real.exp c * ((1+‖A‖)*(1+‖B‖)) := by
  have hc' : Fintype.card (Coord n) = side n := ZMod.card _
  simp only [allowance,prod_mul_distrib,prod_const,card_univ,hc',prod_ite_eq',
    mem_univ,↓reduceIte]
  exact mul_le_mul_of_nonneg_right (Real.one_add_div_pow_le_exp
    ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hc)) (by positivity)

theorem frame_norm {S : Mark X → Op X} (hc : 0 ≤ c)
    (hs : ∑ i, ‖S i‖ ≤ 1+c/(side n:ℝ)) (k : Coord n) :
    ∑ i, ‖framed r A B S k i‖ ≤ allowance r A B c k := by
  have he : 1 ≤ 1+c/(side n:ℝ) := le_add_of_nonneg_right (by positivity)
  by_cases h : k = r.first
  · have hn : k ≠ r.last := h ▸ r.sep
    simp only [framed,allowance,ite_eq_left h,ite_eq_right hn,mul_one,Fintype.sum_option,
      reduceCtorEq,ite_true,ite_false,norm_zero,sum_const_zero,add_zero]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) he)
  by_cases l : k = r.last
  · simp only [framed,allowance,ite_eq_right h,ite_eq_left l,one_mul,Fintype.sum_option,
      reduceCtorEq,ite_true,ite_false,norm_zero,sum_const_zero,add_zero]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) he)
  simpa only [framed,allowance,ite_eq_right h,ite_eq_right l,mul_one] using hs

theorem frame_error {S T : Mark X → Op X} (k : Coord n) :
    ∑ i, ‖framed r A B S k i - framed r A B T k i‖ ≤ ∑ i, ‖S i - T i‖ := by
  apply sum_le_sum
  intro i _
  unfold framed
  split
  · rw [sub_self,norm_zero]; exact norm_nonneg _
  split
  · rw [sub_self,norm_zero]; exact norm_nonneg _
  exact le_rfl

def aggregate (S : Mark X → Op X) :=
  ∑ R : Tape n X, |(cycleProd (fun k => framed r A B S k (R k))).trace|

theorem total_error {S T : Mark X → Op X} (hc : 0 ≤ c)
    (hs : ∑ i, ‖S i‖ ≤ 1+c/(side n:ℝ)) (ht : ∑ i, ‖T i‖ ≤ 1+c/(side n:ℝ)) :
    aggregate r A B S ≤ aggregate r A B T +
      ((side n:ℝ) * ∑ i, ‖S i - T i‖) *
        (traceNorm (Fock X) * (Real.exp c * ((1+‖A‖)*(1+‖B‖)))) := by
  have he := trace_error (framed r A B S) (framed r A B T) (allowance r A B c)
    (allow_one r A B hc) (frame_norm r A B hc hs) (frame_norm r A B hc ht)
    (by positivity) (frame_error r A B)
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (allow_prod r A B hc) traceNorm_pos.le) (by positivity)

end AH.Records
