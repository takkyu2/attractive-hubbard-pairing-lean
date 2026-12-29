module

public import Pairing.ContactCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolute first moment of a two-time rectangular observation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wire Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N n : ℕ} {R : Record X N}
  {S W : Finset (Fin N)} {P Q : Finset (Index X I)}
  {f g : Index X I → X} {a : ℝ}
local notation "Z₀" => Z δ t U μ β
local notation "π₀" => probMass δ t U μ β i

theorem single_read (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (i : I) (μ : ℝ)
    (hβ : 0 < β) (hc : 512*Fintype.card I*t ≤ U) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ), N = side n → side n = m+m →
      ∀ v w : Fin (side n), ∀ x y, (∑ R : Record X (side n), probMass δ t U μ β i R *
        |distinctRead δ t U μ β i R v w x y|) ≤ 65*Z δ t U μ β := by
  have hz := Z_pos δ t U μ β
  filter_upwards [spatial_moment i 1 hs ht hU μ hβ (R := 1) zero_lt_one
    (by simpa using hc) hz] with N h n m hn hm v w x y
  by_cases he : v = w
  · simp only [distinctRead,ite_eq_left he,abs_zero,mul_zero,sum_const_zero]
    positivity
  have hp : Smooth δ (fun _ : Node n X => 0) (dt N * β * U/4) 1 := by
    refine ⟨fun _ _ => ?_,by simp⟩
    rw [sub_zero,abs_zero]; unfold dt; positivity
  have hh := h n m (fun _ => v) (fun _ => w) (fun _ => x) (fun _ => y) (fun _ => 0)
    hn hm (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => he) hp
  simp only [Matrix.det_fin_one,Matrix.submatrix_apply,nodes,attenuation,sub_zero,Real.exp_zero,
    prod_const_one,mul_one,pow_one,grid_value] at hh
  simp only [probMass,distinctRead,ite_eq_right he]
  linarith only [hh]

theorem rect_nn (R : Record X N) (x y : X) :
    0 ≤ rect δ t U μ β i R a S W x y := by unfold rect; positivity

theorem rect_cost (h : ∀ v w : Fin N, ∀ x y, (∑ R : Record X N, π₀ R *
    |distinctRead δ t U μ β i R v w x y|) ≤ 65*Z₀) (ha : 0 ≤ a)
    (hs : S.card * (dt N * a) ≤ 1) (hw : W.card * (dt N * a) ≤ 1) (x y : X) :
    ∑ R : Record X N, π₀ R * rect δ t U μ β i R a S W x y ≤ 65*Z₀ := by
  have hz := Z_pos δ t U μ β
  have hu : 0 ≤ dt N := by unfold dt; positivity
  have hu' (R : Record X N) : π₀ R * rect δ t U μ β i R a S W x y =
      (dt N * a)^2 * ∑ v ∈ S, π₀ R * ∑ w ∈ W, |distinctRead δ t U μ β i R v w x y| := by
    rw [rect,mul_left_comm,← Finset.mul_sum (s := S)]
  simp_rw [hu']
  rw [← Finset.mul_sum,sum_comm (s := univ) (t := S)]
  have hl : ∑ v ∈ S, ∑ R : Record X N, π₀ R * (∑ w ∈ W,
      |distinctRead δ t U μ β i R v w x y|) ≤ ∑ _ ∈ S, ∑ _ ∈ W, 65*Z₀ := by
    refine sum_le_sum fun v _ => ?_
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun w _ => h v w x y
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have h₀ := mul_le_mul hs hw (by positivity) zero_le_one
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : 0 ≤ 65*Z₀) (h₀.trans_eq (one_mul _)))
  exact le_of_eq (by ring)

end AH.Sweep
