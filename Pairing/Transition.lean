module

public import Pairing.Thermal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local transition estimate with a thermal and a virtual contribution -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
namespace AH
section Bound
variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ} {r s : ℝ}

theorem Bound.neg (h : Bound A r) : Bound (-A) r := by
  simpa only [Bound, Matrix.neg_apply, abs_neg] using h

theorem Bound.sub (h : Bound A r) (k : Bound B s) : Bound (A-B) (r+s) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Bound.mono (h : Bound A r) (k : r ≤ s) : Bound A s :=
  ⟨fun i => (h.1 i).trans k,fun i => (h.2 i).trans k⟩

theorem Bound.scale (h : Bound A r) (u : ℝ) : Bound (u • A) (|u| * r) := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    exact h.smul hu
  rw [abs_of_nonpos hu]
  simpa only [neg_smul,neg_neg] using (h.smul (neg_nonneg.mpr hu)).neg

end Bound
namespace GibbsTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ev (A : SqR ι) (β : ℝ) (B : SqR ι) := (Gibbs A β * B).trace

variable (A : SqR ι) (β : ℝ)

theorem ev_eq (B : SqR ι) : ev A β B = (thermal A β * B).trace / total A β := by
  rw [ev,Gibbs,Matrix.smul_mul,trace_smul,smul_eq_mul,div_eq_inv_mul]

theorem ev_add (B C : SqR ι) : ev A β (B+C) = ev A β B + ev A β C := by
  simp only [ev,Matrix.mul_add,trace_add]

theorem ev_sub (B C : SqR ι) : ev A β (B-C) = ev A β B - ev A β C := by
  simp only [ev,Matrix.mul_sub,trace_sub]

theorem ev_smul (r : ℝ) (B : SqR ι) : ev A β (r • B) = r * ev A β B := by
  simp only [ev,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem ev_sum {α : Type} (S : Finset α) (T : α → SqR ι) :
    ev A β (∑ i ∈ S, T i) = ∑ i ∈ S, ev A β (T i) := by
  simp only [ev,Finset.mul_sum,trace_sum]

variable {A β} (ha : A.IsSymm)
include ha

theorem ev_t (β : ℝ) (B : SqR ι) : ev A β Bᵀ = ev A β B := by
  rw [ev, ← trace_transpose, transpose_mul, transpose_transpose, Gibbs_symm ha.eq,
    trace_mul_comm]; rfl

variable [Nonempty ι]

theorem ev_one (β : ℝ) : ev A β 1 = 1 := by
  rw [ev,mul_one,Gibbs_trace ha.eq]

theorem ev_square (β : ℝ) (B : SqR ι) : 0 ≤ ev A β (Bᵀ * B) := by
  rw [ev_eq]
  exact div_nonneg (thermal_square (ha.smul _) _) (total_pos ha.eq β).le

theorem ev_bound {B : SqR ι} {r : ℝ} (h : Bound B r) (β : ℝ) : ev A β B ≤ r := by
  rw [ev_eq, div_le_iff₀ (total_pos ha.eq β)]
  exact symmetric_insertion h (ha.smul _)

theorem ev_square_bound {B : SqR ι} {r : ℝ} (h : Bound B r) (hr : 0 ≤ r) (β : ℝ) :
    ev A β (Bᵀ*B) ≤ r^2 := by
  rw [sq]
  exact ev_bound ha (h.transp.mul h hr hr) _

theorem ev_CS (β : ℝ) (B C : SqR ι) :
    ev A β (Bᵀ*C) ^ 2 ≤ ev A β (Bᵀ*B) * ev A β (Cᵀ*C) := by
  have h (r : ℝ) :
      0 ≤ ev A β (Bᵀ*B) - 2*r*ev A β (Bᵀ*C) + r^2*ev A β (Cᵀ*C) := by
    have e := ev_square ha β (B - r • C)
    rw [transpose_sub,transpose_smul, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      ev_sub, ev_sub, ev_sub, ev_smul, ev_smul, ev_smul, ev_smul,
      ← ev_t ha β (Cᵀ*B), transpose_mul,transpose_transpose] at e
    linarith only [e]
  by_cases e : ev A β (Cᵀ*C) = 0
  · rw [e,mul_zero]
    by_cases w : ev A β (Bᵀ*C) = 0
    · rw [w]; simp
    have hh := h ((ev A β (Bᵀ*B)+1)/ev A β (Bᵀ*C))
    rw [e,mul_zero, add_zero] at hh
    have r : 2 * ((ev A β (Bᵀ*B)+1)/ev A β (Bᵀ*C)) * ev A β (Bᵀ*C) =
        2*(ev A β (Bᵀ*B)+1) := by field_simp
    rw [r] at hh
    linarith only [hh,ev_square ha β B]
  have hp := (ev_square ha β C).lt_of_ne (Ne.symm e)
  have hh := h (ev A β (Bᵀ*C) / ev A β (Cᵀ*C))
  field_simp at hh
  linarith only [hh]

/-- If [A,C] = -E C + W, then the mass from which C lowers energy is small.
The estimate remains valid when E is larger than its stated lower bound U/2. -/
theorem transition_second {C W : SqR ι} {U E b : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (he : U/2 ≤ E)
    (hc : Bound C 1) (hw : ev A β (Wᵀ*W) ≤ b^2)
    (had : ad A C = W - E • C) :
    ev A β (Cᵀ*C) ≤ Real.exp (-(β*U/4)) + 16 * (b/U)^2 := by
  have h := Gibbs_change ha.eq ha.eq C hβ (-U/4)
  rw [add_sub_cancel_right, show -U/4 = -(U/4) by ring, mul_neg,
    ← mul_div_assoc, ← ev, ← ev, ← ev, ← ad, had, Matrix.mul_sub, Matrix.mul_smul,
    ev_sub, ev_smul] at h
  have hcc := ev_bound ha (hc.unit_mul hc.transp) β
  have h0 := ev_square ha β C
  have hs := (ev_CS ha β C W).trans
    (mul_le_mul_of_nonneg_left hw h0)
  have hu := mul_le_mul_of_nonneg_right he h0
  have htop := mul_le_mul_of_nonneg_left hcc (Real.exp_pos (-(β*U/4))).le
  by_contra! hh
  have hh₀ : 16 * (b/U)^2 < ev A β (Cᵀ*C) :=
    (le_add_of_nonneg_left (Real.exp_pos _).le).trans_lt hh
  field_simp at hh₀
  have hq : ev A β (Cᵀ*W) ≤ U/4*ev A β (Cᵀ*C) := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh₀.le h0])
  have h₁ := mul_le_mul_of_nonneg_left hq hβ.le
  have h₂ := mul_le_mul_of_nonneg_left hu hβ.le
  linarith only [h,h₁,h₂,htop,hh,mul_nonneg (show (0:ℝ) ≤ 16 by norm_num) (sq_nonneg (b/U))]

theorem transition_bound {C W : SqR ι} {U E b : ℝ}
    (hβ : 0 < β) (hU : 0 < U) (he : U/2 ≤ E)
    (hc : Bound C 1) (hb : 0 ≤ b) (hw : Bound W b)
    (had : ad A C = W - E • C) :
    ev A β (Cᵀ*C) ≤ Real.exp (-(β*U/4)) + 16 * (b/U)^2 :=
  transition_second ha hβ hU he hc (ev_square_bound ha hw hb β) had

end GibbsTrace
end AH
