module

public import Pairing.TruncatedMinors
public import Pairing.RepeatedTimes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous absolute minor tests in arbitrarily overlapping windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

open Fiber
variable {k : ℕ} {A B : Fin k → Fin n → ℝ} {q h : ℝ}
  {x y : Fin k → X}

variable {ε R₀ D : ℝ}

theorem overlapping (i : I) (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hR : 0 < R₀) (hc : 512*Fintype.card I*t*R₀ ≤ U)
    (hD : 0 ≤ D) (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (A B : Fin k → Fin (side n) → ℝ) (x y : Fin k → X)
      (E : Finset (Record X (side n))) (V : ℝ) (r : Fin k → ℝ), N = side n → side n = m+m →
      Diffuse A (dt N * D) → Diffuse B (dt N * D) → 0 ≤ V → viable δ U β R₀ A B x y V →
      (∀ R ∈ E, q ≤ |(spacetime δ t U μ β i R).det|) →
      (∀ R ∈ E, Reserve (reading δ t U μ β i A B x y R) r) →
      (∑ R ∈ E, probMass δ t U μ β i R) * ∏ a, r a ≤ 2*Z δ t U μ β * 32^k * V + ε := by
  let C := 2*Z δ t U μ β * (k * (envelope X I β t / q))^k
  let K := (k:ℝ)+k
  have hz := Z_pos δ t U μ β
  have hC : 0 ≤ C := by unfold C envelope; positivity
  have hh : Tendsto (fun N => K * (K * (dt N * D * C))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (((Wire.dt_zero.mul_const D).mul_const C).const_mul K).const_mul K
  have hε' := half_pos hε
  filter_upwards [truncated i k hs ht hU μ hβ hR hc hε',probe_total δ t μ i hU hβ,
    hh.eventually (ge_mem_nhds hε')] with N hw hu hN n m A B x y E V r hn hm ha hb hv hv' he hr
  subst N
  have hh' : 0 ≤ dt (side n) * D := by unfold dt; positivity
  refine (reserve_sum ha hb hr).trans ?_
  have h₂ := ha.twice hb hh' (show 0 ≤ 2*Z δ t U μ β * 32^k * V + ε/2 by positivity)
    hC (subsetCost δ t U μ β i x y E) (hw n m A B x y E V rfl hm hv')
    (subset_bound ht hβ hμ hq he hu)
  rw [Fintype.card_fin] at h₂
  refine h₂.trans ((add_le_add le_rfl hN).trans_eq ?_)
  rw [add_assoc,add_halves]

end AH.Sweep
