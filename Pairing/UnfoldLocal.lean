module

public import Pairing.CensusPin

/-! # Two exact disintegrations of the signed thermal trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open GibbsTrace Records Wire

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype σ] [DecidableEq σ] {n : ℕ}

theorem marginal (S : α → SqR ι) (g : Coord n → α → σ) (f : (Coord n → σ) → ℝ) :
    (∑ T : Coord n → α, f (fun k => g k (T k)) * (cycleProd (S ∘ T)).trace) =
    ∑ R : Coord n → σ, f R * (cycleProd
      (fun k => ∑ q, if g k q = R k then S q else 0)).trace := by
  simp_rw [cycle_trace,Matrix.sum_apply,Matrix.ite_apply,Matrix.zero_apply,Fintype.prod_sum]
  simp only [Finset.mul_sum,Function.comp_apply]
  rw [sum_comm,sum_comm (s := (univ : Finset (Coord n → σ)))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_eq_single (fun k => g k (T k))]
  · simp
  · intro R _ h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    have he : g k (T k) ≠ R k := Ne.symm hk
    rw [prod_eq_zero (mem_univ k) (by rw [ite_eq_right he]),mul_zero]
  simp

variable {X J : Type} [Fintype X] [Fintype J] (e : J ↪ X)

theorem resolve (S : Coord n → Op X) :
    (cycleProd S).trace =
    ∑ z : Coord n → Fock J, (cycleProd
      (fun k => select e (z (k-1)) * S k * select e (z k))).trace := by
  simp only [cycle_trace]
  rw [sum_comm (s := univ) (t := univ) (f := fun z : Coord n → Fock J => _)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (restrict e ∘ a)]
  · simp [select,diagonal_mul,mul_diagonal,Function.comp_apply]
  · intro z _ h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    change z k ≠ restrict e (a k) at hk
    apply prod_eq_zero (mem_univ k)
    rw [select,select,Matrix.mul_diagonal,ite_eq_right (Ne.symm hk),mul_zero]
  simp

end AH.Census
