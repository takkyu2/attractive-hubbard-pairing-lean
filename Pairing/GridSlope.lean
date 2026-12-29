module

public import Pairing.GridResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Current readout in normalized records and the lower-bound direction of the limit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n : ℕ}

def score (T : Record X n) := drift δ t U μ β i T / (spacetime δ t U μ β i T).det

theorem score_readout (T : Record X n) :
    score δ t U μ β i T =
    let R := padded 0 (fun j => program δ t U μ β i (dt n) (T j))
    ∑ j, (R j).c * (spacetime δ t U μ β i T)⁻¹ (j,(R j).x) (j,(R j).y) := by
  simp only [score,drift,measured,spacetime,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
    Ring.inverse_eq_inv,Finset.sum_div]
  refine sum_congr rfl (fun j _ => ?_)
  rw [div_eq_mul_inv,mul_assoc,mul_comm _ (_⁻¹)]

theorem drift_bound (T : Record X n) :
    (spacetime δ t U μ β i T).det^2 * score δ t U μ β i T ^ 2 ≤ drift δ t U μ β i T ^ 2 := by
  by_cases h : (spacetime δ t U μ β i T).det = 0
  · simpa [h] using sq_nonneg (drift δ t U μ β i T)
  rw [score,← mul_pow,mul_div_cancel₀ _ h]

theorem response_from_score {L : ℕ} (hL : 0 < L) (hβ : 0 < β) (hU : 0 ≤ U) (C : ℝ)
    (h : ∃ᶠ n in atTop,
      C * ((∑ T : Record X n, mass U β T * (spacetime δ t U μ β i T).det^2) * Fintype.card X) ≤
        β * ∑ T : Record X n, mass U β T *
          ((spacetime δ t U μ β i T).det^2 * score δ t U μ β i T ^ 2)) :
    C ≤ stiffness δ t U μ β i L - response δ t U μ β i true L := by
  by_contra! hlt
  obtain ⟨n,he,hm,hp,hq⟩ := (h.and_eventually ((Records.mass_nonneg X hU hβ.le).and
    (((grid_partition δ t U μ β i).eventually (lt_mem_nhds (Z_pos ..))).and
    ((grid_response δ t U μ β i hL hβ).eventually (gt_mem_nhds hlt))))).exists
  exact hq.not_ge ((le_div_iff₀ (mul_pos hp (by positivity : 0 < (Fintype.card X:ℝ)))).mpr
    (he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun T _ =>
      mul_le_mul_of_nonneg_left (drift_bound ..) (hm T)) hβ.le)))

end AH.Sweep
