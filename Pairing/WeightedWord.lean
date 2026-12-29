module

public import Pairing.ObservationError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total variation with arbitrarily many observations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Census
open GibbsTrace Records

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] {n : ℕ}

theorem weighted_word (T S : α → SqR ι) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∑ a, ‖T a‖ ≤ 1+b/(n:ℝ)) (hS : ∑ a, ‖S a‖ ≤ 1+b/(n:ℝ))
    (f : (Fin n → α) → ℝ) (hf : ∀ R, |f R| ≤ 1) :
    |(∑ R, f R * (atWord (fun _ => T) R).trace) -
        ∑ R, f R * (atWord (fun _ => S) R).trace| ≤
      ((n:ℝ) * ∑ a, ‖T a - S a‖) * (traceNorm ι * Real.exp b) := by
  have h := word_error (fun _ : Fin n => T) (fun _ => S) (fun _ => 1+b/(n:ℝ))
    (d := fun _ => ∑ a, ‖T a - S a‖) (fun _ => le_add_of_nonneg_right (by positivity))
    (fun _ => hT) (fun _ => hS) (fun _ => by positivity) (fun _ => le_rfl)
  simp only [sum_const,prod_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← sum_sub_distrib,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (Real.one_add_div_pow_le_exp
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hb)) (by positivity))) traceNorm_pos.le)
  rw [Finset.mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro R _
  rw [← mul_sub,abs_mul,← trace_sub,← Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf R)).trans
    ((traceLinearMap ι ℝ ℝ).toContinuousLinearMap.bound.choose_spec.2 _)

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I)

theorem combined_trace (R : Record X (side n)) :
    (atWord (fun _ => Sweep.combined δ t U μ β i (dt (side n))) R).trace =
      mass U β R * (Sweep.spacetime δ t U μ β i R).det ^ 2 := by
  let A := fun k => (Sweep.letters δ t U μ β i (dt (side n)) (R ((Wire.zIndex n).symm k))).val
  let p := fun k => rates (β*U/2) (β*U/2 * Fintype.card X) (dt (side n)) (R ((Wire.zIndex n).symm k))
  have he := kron_trace A A p
  rw [← Equiv.prod_comp (Wire.zIndex n) p] at he
  rw [Sweep.grid_value,Sweep.weight_eq,Sweep.word,chain_val,pow_two]
  simpa only [A,p,Wire.cycleProd,Function.comp_def,Equiv.symm_apply_apply,
    mass,Records.weight,atWord,Sweep.combined] using! he

theorem coupled {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (f : Record X (side n) → ℝ), N = side n → (∀ R, |f R| ≤ 1) →
    |(∑ R, f R * (mass U β R * (Sweep.spacetime δ t U μ β i R).det ^ 2)) -
      ∑ R, f R * (atWord (fun _ => raw δ t U μ β (dt (side n))) R).trace| ≤ ε := by
  obtain ⟨b,hb,he,hf⟩ := comparison δ t U μ β i
  have hu := he.mul_const (traceNorm (Fock X) * Real.exp b)
  rw [zero_mul] at hu
  filter_upwards [hf,hu.eventually (ge_mem_nhds hε)] with N hv hd n f hn h
  subst N
  simp_rw [← combined_trace]
  exact (weighted_word _ _ hb hv.1 hv.2 f h).trans hd

end AH.Census
