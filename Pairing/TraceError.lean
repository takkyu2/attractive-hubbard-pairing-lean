module

public import Pairing.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summed approximation error before taking a record expectation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace Wire

section
variable {k : ℕ} {E α : Type} [NormedRing E] [NormOneClass E] [Fintype α]
  (T S : Fin k → α → E) (b : Fin k → ℝ) {d : Fin k → ℝ}

def atWord (R : Fin k → α) : E := (List.ofFn fun i => T i (R i)).prod

theorem word_bound (h : ∀ i, ∑ a, ‖T i a‖ ≤ b i) :
    ∑ R : Fin k → α, ‖atWord T R‖ ≤ ∏ i, b i := by
  induction k with
  | zero => simp [atWord]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := k) fun _ => α),Fintype.sum_prod_type,Fin.prod_univ_succ]
    have hk := ih (fun i a => T i.succ a) (fun i => b i.succ) (fun i => h i.succ)
    apply le_trans _ (mul_le_mul (h 0) hk (by positivity)
      (show 0 ≤ b 0 from le_trans (by positivity) (h 0)))
    rw [Finset.sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro R _
    simp only [atWord,List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    exact norm_mul_le ..

theorem word_error (hb : ∀ i, 1 ≤ b i)
    (hT : ∀ i, ∑ a, ‖T i a‖ ≤ b i) (hS : ∀ i, ∑ a, ‖S i a‖ ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, ∑ a, ‖T i a-S i a‖ ≤ d i) :
    ∑ R : Fin k → α, ‖atWord T R-atWord S R‖ ≤ (∑ i, d i) * ∏ i, b i := by
  induction k with
  | zero => simp [atWord]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := k) fun _ => α),Fintype.sum_prod_type,Fin.prod_univ_succ]
    let T' (i : Fin k) := T i.succ
    let S' (i : Fin k) := S i.succ
    let p := ∏ i : Fin k, b i.succ
    have hs : 0 ≤ b 0 := zero_le_one.trans (hb 0)
    have hp : 0 ≤ p := prod_nonneg fun _ _ => zero_le_one.trans (hb _)
    have hx : ∑ R, ‖atWord T' R‖ ≤ p := word_bound T' _ fun i => hT i.succ
    have hy : ∑ R, ‖atWord T' R-atWord S' R‖ ≤ (∑ i : Fin k, d i.succ)*p :=
      ih T' S' (fun i => b i.succ) (d := fun i => d i.succ) (fun i => hb _) (fun i => hT _) (fun i => hS _) (fun i => hd _) (fun i => he _)
    have hu := add_le_add (mul_le_mul (he 0) hx (by positivity) (hd 0))
      (mul_le_mul (hS 0) hy (by positivity) hs)
    refine le_trans ?_ (hu.trans ?_)
    · rw [Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro a _
      rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro R _
      simp only [atWord,List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      change ‖T 0 a*atWord T' R - S 0 a*atWord S' R‖ ≤ _
      rw [show T 0 a*atWord T' R - S 0 a*atWord S' R =
          (T 0 a-S 0 a)*atWord T' R + S 0 a*(atWord T' R - atWord S' R) by
            rw [sub_mul,mul_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
    rw [Fin.sum_univ_succ]
    change _ ≤ (d 0 + ∑ i : Fin k, d i.succ) * (b 0*p)
    linarith only [mul_le_mul_of_nonneg_right (hb 0) (mul_nonneg (hd 0) hp)]
end

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] {n : ℕ}

def traceNorm (ι : Type) [Fintype ι] : ℝ :=
  (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.bound.choose

omit [DecidableEq ι] [Nonempty ι] in
theorem traceNorm_pos : 0 < traceNorm ι :=
  (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.bound.choose_spec.1

theorem trace_error_sum (T S : Coord n → α → SqR ι) (b : Coord n → ℝ) {d : Coord n → ℝ}
    (hb : ∀ i, 1 ≤ b i) (hT : ∀ i, ∑ a, ‖T i a‖ ≤ b i) (hS : ∀ i, ∑ a, ‖S i a‖ ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, ∑ a, ‖T i a-S i a‖ ≤ d i) :
    ∑ R : Coord n → α, |(cycleProd (fun i => T i (R i))).trace| ≤
      (∑ R : Coord n → α, |(cycleProd (fun i => S i (R i))).trace|) +
      traceNorm ι * ((∑ i, d i) * ∏ i, b i) := by
  let e := (zIndex n).arrowCongr (Equiv.refl α)
  rw [← Equiv.sum_comp e,← Equiv.sum_comp e,← Equiv.prod_comp (zIndex n),← Equiv.sum_comp (zIndex n) d]
  have ha := word_error (T ∘ zIndex n) (S ∘ zIndex n) (b ∘ zIndex n) (d := d ∘ zIndex n) (fun i => hb _)
    (fun i => hT _) (fun i => hS _) (fun i => hd _) (fun i => he _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha traceNorm_pos.le))
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hs (U : Coord n → α → SqR ι) :
      cycleProd (fun i => U i (e j i)) = atWord (U ∘ zIndex n) j := by
    simp only [cycleProd,atWord,Function.comp_def]
    congr 2
    funext i; simp [e]
  rw [hs,hs,add_comm]
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans ?_))
  rw [← trace_sub,← Real.norm_eq_abs]
  exact (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.bound.choose_spec.2 _

theorem trace_error (T S : Coord n → α → SqR ι) (b : Coord n → ℝ) {d : ℝ}
    (hb : ∀ i, 1 ≤ b i) (hT : ∀ i, ∑ a, ‖T i a‖ ≤ b i) (hS : ∀ i, ∑ a, ‖S i a‖ ≤ b i)
    (hd : 0 ≤ d) (he : ∀ i, ∑ a, ‖T i a-S i a‖ ≤ d) :
    ∑ R : Coord n → α, |(cycleProd (fun i => T i (R i))).trace| ≤
      (∑ R : Coord n → α, |(cycleProd (fun i => S i (R i))).trace|) +
      traceNorm ι * ((side n:ℝ)*d * ∏ i, b i) := by
  simpa only [sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul] using!
    trace_error_sum T S b (d := fun _ => d) hb hT hS (fun _ => hd) he

end AH.Records
