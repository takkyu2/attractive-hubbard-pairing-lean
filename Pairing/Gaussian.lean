module

public import Pairing.Layers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite-period heat-trace estimate at a mesoscopic time -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Spectral

theorem telescope {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ) :
    (∑ k ∈ range n, 2 / (1 + u * k)^2) ≤ 4/u := by
  let f (k : ℕ) := 4 / (u * (1+u*k))
  have he (k : ℕ) : 2/(1+u*k)^2 ≤ f k - f (k+1) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    have hp : 0 < 1+u*k := by positivity
    have hq : 0 < 1+u*((k:ℝ)+1) := by positivity
    field_simp
    nlinarith only [mul_nonneg hu.le
      (show 0 ≤ 1+u*k-u by nlinarith [mul_nonneg hu.le (Nat.cast_nonneg (α:=ℝ) k)])]
  apply (sum_le_sum (fun k _ => he k)).trans
  rw [sum_range_sub']
  apply (sub_le_self _ (by unfold f; positivity)).trans
  simp [f]

theorem gauss_bound {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(4*x)^2) ≤ 2 / (1+x)^2 := by
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [Real.add_one_le_exp ((4*x)^2),sq_nonneg (x-1),sq_nonneg x]

variable {n : ℕ} [NeZero n] {σ : ℝ}

theorem gauss_one (hσ : 0 < σ) (_hn : σ ≤ n) (x : ZMod n) :
    Real.exp (-σ^2 * ‖ZMod.stdAddChar x - 1‖^2) ≤
      2 / (1 + (σ/n) * dist x)^2 := by
  have hs : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he : 4 * (σ/n * (dist x:ℝ)) ≤ σ * ‖ZMod.stdAddChar x - 1‖ :=
    (show 4 * (σ/n * (dist x:ℝ)) = σ * (4 * (dist x:ℝ) / n) by ring).le.trans
      (mul_le_mul_of_nonneg_left (frequency x) hσ.le)
  refine le_trans ?_ (gauss_bound (by positivity : 0 ≤ σ/n * (dist x:ℝ)))
  apply Real.exp_le_exp.mpr
  rw [neg_mul,← mul_pow]
  exact neg_le_neg (pow_le_pow_left₀ (by positivity) he 2)

theorem gaussian_cycle (hσ : 0 < σ) (hn : σ ≤ n) :
    (∑ x : ZMod n, Real.exp (-σ^2 * ‖ZMod.stdAddChar x - 1‖^2)) ≤ 8*n/σ := by
  let a (k : ℕ) := 2 / (1 + (σ/n) * k)^2
  have h : ∀ x ∈ (univ : Finset (ZMod n)), dist x ∈ range n :=
    fun x _ => mem_range.mpr (dist_lt x)
  apply (sum_le_sum (s := univ) fun x _ => gauss_one hσ hn x).trans
  change ∑ x : ZMod n, a (dist x) ≤ _
  rw [← sum_fiberwise_of_maps_to h]
  have e (k : ℕ) :
      (∑ x : ZMod n with dist x = k, a (dist x)) ≤ 2 * a k := by
    have hw : (univ.filter fun x : ZMod n => dist x = k) ⊆ strand n k := by
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact strand_mem x
    rw [sum_congr rfl (fun x hx => congrArg a (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hw).trans (strand_card n k))
      (by unfold a; positivity)
  apply (sum_le_sum fun k _ => e k).trans
  rw [← Finset.mul_sum]
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact (mul_le_mul_of_nonneg_left (telescope (div_pos hσ hp) ((div_le_one hp).mpr hn) n)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp; ring)

theorem gaussian (I : Type) [Fintype I] (hσ : 0 < σ) (hn : σ ≤ n) :
    (∑ k : Torus I n, Real.exp (-σ^2 * dispersion k)) ≤
      (8*(n:ℝ)/σ)^Fintype.card I := by
  let a (x : ZMod n) := Real.exp (-σ^2 * ‖ZMod.stdAddChar x - 1‖^2)
  have he : (∏ _i : I, ∑ x : ZMod n, a x) =
      ∑ k : Torus I n, ∏ i : I, a (k i) :=
    Fintype.prod_sum (κ := fun _ : I => ZMod n) (fun _ x => a x)
  simp only [dispersion,Finset.mul_sum,Real.exp_sum]
  change (∑ k : Torus I n, ∏ i : I, a (k i)) ≤ _
  rw [← he,prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (gaussian_cycle hσ hn) _

end AH.Spectral
