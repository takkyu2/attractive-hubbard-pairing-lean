module

public import Pairing.SeasonSchedule
public import Pairing.PricingRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive coupling cutoff before lattice size, inverse temperature and fine mesh -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable {P : Design I K} (V : P.Dilute H ξ ν)

namespace Dilute

variable {V} (S : V.Schedule i) {x : ℝ}

namespace Schedule

structure Costs (S : V.Schedule i) (t U x : ℝ) : Prop where
  pos : 0 < ξ
  one : ξ ≤ 1
  prices : V.calibrated S.B S.q S.W (dilate t U)
  screen : V.screening x (dilate t U)
  volume : ((Trio.runLength V.A+1:ℕ):ℝ)*(3*V.count) ≤ dilate t U

theorem cutoff (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∃ x ε : ℝ, 0 < ε ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ε → S.Costs t U x := by
  obtain ⟨h₁,h₂⟩ := P.margin_ok H hx hy
  have he : ∀ᶠ y in atTop, V.calibrated S.B S.q S.W y :=
    Pricing.prepared S.sizes.rate.1 h₁ h₂ (Trio.precision_pos _ _) S.small S.price
  obtain ⟨e,he',ha⟩ := eventually_dilate (he.and
    (eventually_ge_atTop (((Trio.runLength V.A+1:ℕ):ℝ)*(3*V.count))))
  obtain ⟨x,f,hf,hb⟩ := Pricing.screening 3 V.labels (P.threshold+8+1) 1 (screen_pos hx)
  refine ⟨x,min e f,lt_min he' hf,?_⟩
  intro t U ht hU h
  obtain ⟨h₃,h₄⟩ := ha t U ht hU (lt_min_iff.mp h).1
  exact ⟨hx,hy,h₃,hb t U ht hU (lt_min_iff.mp h).2,h₄⟩

variable {S}

theorem Costs.draw (h : S.Costs t U x) :
    1 / Pricing.root (dilate t U) ≤ x^(1+4:ℕ) := by
  have hv : 0 < Pricing.root (dilate t U) := by linarith only [h.screen.floor]
  exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) hv.le).trans
    (h.screen.high.trans (pow_le_pow_of_le_one h.screen.pos.le h.screen.small (by omega)))

theorem Costs.refine (h : S.Costs t U x) (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ j in atTop, V.fees S.B S.q t U β j :=
  (Pricing.Calibrated.mesh h.prices hU hβ).mono fun _ he => he.2

end Schedule

end Dilute

end Design

end AH.Mosaic.Atlas
