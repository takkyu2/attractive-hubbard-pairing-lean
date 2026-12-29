module

public import Pairing.GridMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exponential moments of the total number of pinned stages -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open Records

variable {X I : Type} {n : ℕ} (T : Record X n)

def occupiedSteps := univ.filter fun j => T j ≠ none

theorem count_exp : 2^(occupiedSteps T).card =
    ∏ j, (if T j ≠ none then (2:ℝ) else 1) := by rw [← prod_filter,prod_const,occupiedSteps]

variable [Fintype X] {U β : ℝ}

theorem pay_count (X : Type) [Fintype X] (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ T : Record X N,
      2^(occupiedSteps T).card * mass U β T ≤
        Real.exp (β*U*Fintype.card X) * mass (2*U) β T := by
  let a := β*U/2
  let c := a*Fintype.card X
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have ht := Wire.dt_zero.mul_const c
  rw [zero_mul] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with N hN hs T
  have hn : 0 < (N:ℝ) := by positivity
  have hx : 0 ≤ dt N*c := by unfold dt; positivity
  have he : Real.exp (β*U*Fintype.card X) =
      ∏ _ : Fin N, Real.exp (2*(dt N*c)) := by
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
    congr 1
    unfold dt c a
    field_simp
  rw [count_exp,he,mass,mass,weight,weight,← prod_mul_distrib,← prod_mul_distrib]
  rw [show β*(2*U)/2 = 2*a by unfold a; ring,mul_assoc 2 a]
  apply prod_le_prod₀
  · intro j _
    unfold c a at hs
    cases T j <;> simp [rates] <;> first | unfold dt; positivity | linarith only [hs]
  intro j _
  cases T j with
  | none =>
    change 1 * (1-dt N*c) ≤ Real.exp (2*(dt N*c)) * (1-dt N*(2*c))
    have hd : 0 ≤ 1-dt N*(2*c) := by linarith only [hs]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hd)
    linarith only [mul_nonneg hx (sub_nonneg.mpr hs)]
  | some p =>
    change 2 * (dt N*a) ≤ Real.exp (2*(dt N*c)) * (dt N*(2*a))
    rw [mul_left_comm 2]
    exact le_mul_of_one_le_left (by unfold dt; positivity) (Real.one_le_exp_iff.mpr (by positivity))

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t μ : ℝ) (i : I)

theorem same_program (U β u : ℝ) (p : Option (X × Bool)) :
    program δ t (2*U) (μ-U/2) β i u p = program δ t U μ β i u p := by
  cases p
  · simp only [program,show μ-U/2+2*U/2 = μ+U/2 by ring]
  rfl

theorem same_grid (U β : ℝ) (T : Record X n) :
    spacetime δ t (2*U) (μ-U/2) β i T = spacetime δ t U μ β i T := by
  simp only [spacetime,same_program]

end AH.Sweep
