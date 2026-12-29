module

public import Pairing.ManyBound
public import Pairing.RecordLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniformity in all insertion times at fixed order, volume and temperature -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wire.Many
open Records

variable {n l : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {δ : I → X} {t U μ β R b C : ℝ} (M : Finset (Coord n)) (A : Coord n → Op X)

def budget (b C : ℝ) (k : Coord n) :=
  (1+b/(side n:ℝ)) * if k ∈ M then C else 1

variable (hb : 0 ≤ b) (hC : 1 ≤ C) (hA : ∀ k ∈ M, ‖A k‖ ≤ C)

include hb hC in
theorem budget_one (k : Coord n) : 1 ≤ budget M b C k := by
  refine one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ?_
  split <;> simp [hC]

include hb hC in
theorem budget_prod (hl : M.card ≤ l) : ∏ k, budget M b C k ≤ Real.exp b * C^l := by
  have hc : Fintype.card (Coord n) = side n := ZMod.card _
  simp only [budget,prod_mul_distrib,prod_const,card_univ,hc,prod_ite_mem,univ_inter]
  have hp : 0 ≤ C := zero_le_one.trans hC
  exact mul_le_mul (Real.one_add_div_pow_le_exp
    ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hb)) (pow_le_pow_right₀ hC hl)
    (by positivity) (by positivity)

omit [AddCommGroup X] in
include hb hA in
theorem norm_step {S : Mark X → Op X} (hs : ∑ i, ‖S i‖ ≤ 1+b/(side n:ℝ)) (k : Coord n) :
    ∑ i, ‖place M A S k i‖ ≤ budget M b C k := by
  by_cases h : k ∈ M
  · simp only [place,budget,ite_eq_left h,Fintype.sum_option,reduceCtorEq,
      ite_true,ite_false,norm_zero,sum_const_zero,add_zero]
    have he := hA k h
    exact he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he) (le_add_of_nonneg_right (by positivity)))
  simpa only [place,budget,ite_eq_right h,mul_one] using hs

omit [AddCommGroup X] in
include hb hC hA in
theorem error {S T : Mark X → Op X} (hl : M.card ≤ l)
    (hs : ∑ i, ‖S i‖ ≤ 1+b/(side n:ℝ)) (ht : ∑ i, ‖T i‖ ≤ 1+b/(side n:ℝ)) :
    total M A S ≤ total M A T + ((side n:ℝ)*∑ i, ‖S i-T i‖) *
      (traceNorm (Fock X) * (Real.exp b * C^l)) := by
  have hd (k : Coord n) : ∑ i, ‖place M A S k i - place M A T k i‖ ≤ ∑ i, ‖S i - T i‖ := by
    apply sum_le_sum
    intro i _
    unfold place
    split
    · rw [sub_self,norm_zero]; exact norm_nonneg _
    exact le_rfl
  have he := trace_error (place M A S) (place M A T) (budget M b C)
    (budget_one M hb hC) (norm_step M A hb hA hs) (norm_step M A hb hA ht) (by positivity) hd
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (budget_prod M hb hC hl) traceNorm_pos.le) (by positivity)

include hC in
theorem uniform (W : Type) [Fintype W] (l : ℕ) (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hc : 512*Fintype.card I*t*R ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (r : Rays n X W) (M : Finset (Coord n)) (A : Coord n → Op X)
      (p : Node n X → ℝ), N = side n → side n = m+m → Setup r M → M.card ≤ l →
      (∀ k ∈ M, ‖A k‖ ≤ C) → (∀ k ∈ M, ∀ z, Shift (spin z) (A k) (delta r (k,z))) →
      (∀ k ∈ M, UnitCross (A k)) → Smooth δ p (dt N * β * U/4) R →
      total M A (exactStep δ t U μ β (dt N)) ≤ 4^M.card * (2*Z δ t U μ β) *
        (∏ i, Real.exp (p (arrive r i) - p (depart r i))) * 2^(Fintype.card W) + ε := by
  obtain ⟨b,hb,he,hf⟩ := branch_bound δ t U μ β
  have hu := he.mul_const (traceNorm (Fock X) * (Real.exp b * C^l))
  rw [zero_mul] at hu
  filter_upwards [eventual_bound W hs ht hU μ hβ hR hc,hf,
    hu.eventually (ge_mem_nhds hε)] with N ho hv hd n m r M A p hn hm hr hl ha hq hA hsm
  subst N
  exact (error M A hb hC ha hl hv.1 hv.2).trans
    (add_le_add (ho n m r M A p rfl hm hr hq hA hsm) hd)

end AH.Wire.Many
