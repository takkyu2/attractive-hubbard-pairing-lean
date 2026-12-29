module

public import Pairing.Transition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Root-mean-square estimates in a Gibbs state
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace

namespace AH
section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem column_bound {B : Matrix I I ℝ} {r : ℝ} (h : Bound B r) (A : Matrix I I ℝ) (i : I) :
    2 * (Aᵀ * B * A) i i ≤ r * ((Aᵀ*A) i i + (Aᵀ*A) i i) := by
  have h₁ (p q : I) :
      2 * ((A p i * B p q) * A q i) ≤ A p i ^ 2 * |B p q| + A q i ^ 2 * |B p q| := by
    rcases le_total 0 (B p q) with he|he
    · rw [abs_of_nonneg he]
      nlinarith [mul_nonneg (sq_nonneg (A p i - A q i)) he]
    rw [abs_of_nonpos he]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (A p i + A q i)) he]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine (sum_le_sum (fun q _ => sum_le_sum (fun p _ => h₁ p q))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, sum_comm]
  refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun q _ => ?_)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.1 p) (sq_nonneg _)
  · rw [← Finset.mul_sum, ← sq, mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2 q) (sq_nonneg _)


omit [DecidableEq I] in
theorem column_trace {B : Matrix I I ℝ} {r : ℝ} (h : Bound B r) (C : Matrix I I ℝ) :
    (Cᵀ*B*C).trace ≤ r * (Cᵀ*C).trace := by
  have e := sum_le_sum (s := univ) fun i _ => column_bound h C i
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib] at e
  change 2 * (Cᵀ*B*C).trace ≤ r * ((Cᵀ*C).trace + (Cᵀ*C).trace) at e
  linarith

end

namespace GibbsTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def rms (A : SqR ι) (β : ℝ) (B : SqR ι) := Real.sqrt (ev A β (Bᵀ*B))

omit [Nonempty ι] in
theorem rms_nonneg (A : SqR ι) (β : ℝ) (B : SqR ι) : 0 ≤ rms A β B := Real.sqrt_nonneg _

variable {A : SqR ι} (ha : A.IsSymm) (β : ℝ)
include ha

theorem rms_sq (B : SqR ι) : rms A β B ^ 2 = ev A β (Bᵀ*B) :=
  Real.sq_sqrt (ev_square ha β B)

theorem rms_CS (B C : SqR ι) :
    |ev A β (Bᵀ*C)| ≤ rms A β B * rms A β C := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nonneg ..) (rms_nonneg ..))
  rw [sq_abs, mul_pow,rms_sq ha,rms_sq ha]
  exact ev_CS ha β B C

theorem rms_add (B C : SqR ι) :
    rms A β (B+C) ≤ rms A β B + rms A β C := by
  apply le_of_sq_le_sq _ (add_nonneg (rms_nonneg ..) (rms_nonneg ..))
  rw [add_sq, rms_sq ha,rms_sq ha,rms_sq ha,transpose_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add, ev_add, ev_add, ev_add,← ev_t ha β (Cᵀ*B), transpose_mul,transpose_transpose]
  linarith only [(le_abs_self _).trans (rms_CS ha β B C)]

theorem rms_smul (r : ℝ) (B : SqR ι) :
    rms A β (r • B) = |r| * rms A β B := by
  apply (sq_eq_sq₀ (rms_nonneg ..) (mul_nonneg (abs_nonneg r) (rms_nonneg ..))).mp
  rw [mul_pow,sq_abs,rms_sq ha,rms_sq ha,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,ev_smul, ev_smul]
  ring

theorem rms_sub (B C : SqR ι) :
    rms A β (B-C) ≤ rms A β B + rms A β C := by
  have h := rms_add ha β B ((-1:ℝ) • C)
  rw [rms_smul ha,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  exact h

theorem rms_sum {α : Type} (s : Finset α) (B : α → SqR ι) :
    rms A β (∑ i ∈ s, B i) ≤ ∑ i ∈ s, rms A β (B i) := by
  induction s using Finset.induction_on with
  | empty => simp [rms,ev]
  | @insert a s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (rms_add ha β _ _).trans (by gcongr)

theorem ev_sandwich {B : SqR ι} {r : ℝ} (h : Bound B r) (C : SqR ι) :
    ev A β (Cᵀ * B * C) ≤ r * ev A β (Cᵀ*C) := by
  rw [ev_eq,ev_eq,← mul_div_assoc, div_le_div_iff_of_pos_right (total_pos ha.eq β)]
  obtain ⟨S,hS,_,e⟩ := gibbs_sqrt (ha.smul (-β))
  have q := column_trace h (C*S)
  rw [transpose_mul,hS.eq, ← mul_assoc,trace_mul_cycle, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, trace_mul_cycle _ C S, ← mul_assoc] at q
  rw [thermal,e]
  simpa only [mul_assoc] using q

theorem rms_mul {B : SqR ι} {r : ℝ} (h : Bound B r) (hr : 0 ≤ r) (C : SqR ι) :
    rms A β (B*C) ≤ r * rms A β C := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (rms_nonneg ..))
  rw [mul_pow,rms_sq ha,rms_sq ha,transpose_mul,← mul_assoc,mul_assoc Cᵀ Bᵀ,sq r]
  exact ev_sandwich ha β (h.transp.mul h hr hr) _

theorem rms_contract {B : SqR ι} (h : Bound B 1) (C : SqR ι) :
    rms A β (B*C) ≤ rms A β C := by simpa using rms_mul ha β h zero_le_one C

theorem rms_bound {B : SqR ι} {r : ℝ} (h : Bound B r) (hr : 0 ≤ r) :
    rms A β B ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [rms_sq ha]
  exact ev_square_bound ha h hr β

end GibbsTrace
end AH
