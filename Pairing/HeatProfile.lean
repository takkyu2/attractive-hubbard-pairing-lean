module

public import Pairing.HeatMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Summable site weights at a freely chosen length scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}



variable {q : ℝ}

theorem telescoping (hq : 0 < q) (h : q ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, Real.exp (-q * i) ≤ 2/q := by
  have he : Real.exp (-q) * (1+q) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
    exact Real.add_one_le_exp _
  have hu : q + 2*Real.exp (-q) ≤ 2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1+q by positivity)
    linarith only [he,mul_nonneg (sub_nonneg.mpr h) hq.le]
  let f (i : ℕ) := Real.exp (-q*i)*(2/q)
  have hx (i : ℕ) : Real.exp (-q*i) ≤ f i - f (i+1) := by
    simp only [f,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,mul_assoc,← mul_sub]
    apply le_mul_of_one_le_right (Real.exp_pos _).le
    field_simp
    linarith only [hu]
  apply (sum_le_sum fun i _ => hx i).trans
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])

theorem dist_series (hq : 0 < q) (h : q ≤ 1) :
    ∑ z : ZMod L, Real.exp (-q * Spectral.dist z) ≤ 4/q := by
  have he : ∀ z ∈ (univ : Finset (ZMod L)), Spectral.dist z ∈ range L :=
    fun z _ => mem_range.mpr (dist_lt z)
  rw [← sum_fiberwise_of_maps_to he]
  have hu (k : ℕ) :
      ∑ z : ZMod L with Spectral.dist z = k, Real.exp (-q * Spectral.dist z) ≤
        2 * Real.exp (-q * k) := by
    have hw : (univ.filter fun z : ZMod L => Spectral.dist z = k) ⊆ strand L k := by
      intro z hz
      rw [← (mem_filter.mp hz).2]
      exact strand_mem z
    rw [sum_congr rfl (g := fun _ => Real.exp (-q * k))
      (fun z hz => by rw [(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hw).trans (strand_card L k))
      (Real.exp_pos _).le
  apply (sum_le_sum fun k _ => hu k).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (telescoping hq h _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end AH.Census.Group.Heat
