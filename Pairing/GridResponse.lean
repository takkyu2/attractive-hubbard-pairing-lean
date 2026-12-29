module

public import Pairing.GridJet
public import Pairing.GridSignal
import Mathlib.Tactic.Positivity

/-! # All three observables from the same sparse matrix -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n : ℕ}

def drift (T : Record X n) :=
  measured (padded 0 (fun j => program δ t U μ β i (dt n) (T j)))

theorem drift_eq (T : Record X n) : drift δ t U μ β i T = derivative (rows δ t U μ β i T) :=
  measured_padded 0 _

theorem grid_response {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    Tendsto (fun n => β * (∑ T : Record X n, mass U β T * drift δ t U μ β i T ^ 2) /
      ((∑ T : Record X n, mass U β T * (spacetime δ t U μ β i T).det ^ 2) * Fintype.card X))
      atTop (𝓝 (stiffness δ t U μ β i L - response δ t U μ β i true L)) := by
  simpa only [drift_eq,grid_value,sensitivity,partition] using
    stiffness_limit δ t U μ β i hL hβ

theorem resolvent_le {α : Type} [Fintype α] [DecidableEq α] (M : SqR α) (x y : α) :
    M.det^2 * M⁻¹ x y ^ 2 ≤ M.adjugate x y ^ 2 := by
  rw [← mul_pow,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  by_cases h : M.det = 0
  · simpa [h] using sq_nonneg (M.adjugate x y)
  rw [mul_inv_cancel_left₀ h]

theorem pair_from_inverse (x y : X) (C : ℝ) (hU : 0 ≤ U) (hβ : 0 ≤ β)
    (h : ∃ᶠ n in atTop,
      C * (∑ T : Record X n, mass U β T * (spacetime δ t U μ β i T).det^2) ≤
        ∑ T : Record X n, mass U β T *
          ((spacetime δ t U μ β i T).det^2 * (spacetime δ t U μ β i T)⁻¹ (0,x) (0,y) ^ 2)) :
    C ≤ G δ t U μ β x y := by
  by_contra! hlt
  obtain ⟨n,he,hm,hp,hq⟩ := (h.and_eventually ((Records.mass_nonneg X hU hβ).and
    (((grid_partition δ t U μ β i).eventually (lt_mem_nhds (Z_pos ..))).and
    ((grid_correlation δ t U μ β i x y).eventually (gt_mem_nhds hlt))))).exists
  exact hq.not_ge ((le_div_iff₀ hp).mpr (he.trans (sum_le_sum (fun T _ =>
    mul_le_mul_of_nonneg_left (resolvent_le _ _ _) (hm T)))))

end AH.Sweep
