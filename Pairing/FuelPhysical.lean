module

public import Pairing.FuelLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform seed funding from the physical traces at the selected bridge scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Excess Sweep.Panel

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ q D H η E F G ε t T : ℝ} {ξ : I → ℤ}
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}
local notation "F₆" => fill I m
local notation "Q₆" => seedToll I H η R y ν Δ

variable {K v : ℝ}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "a₄" => ((w₄:ℕ):ℝ)
local notation "σ₄" => (v*a₄)
local notation "ρ₄" => baseDensity I K ν
local notation "b₄" => occupancyCap I K ν
local notation "c₄" => physicalFactor K
local notation "r₄" => seedRate I m w₄ c₄

variable (h : Coupled K ν v m)
include h

theorem Coupled.unit : 1 ≤ x₀ := (by norm_num : (1:ℝ) ≤ 2).trans h.large

theorem Coupled.pay (hv : v ≤ timeShare I b c₄)
    (ht : Q₆ ≤ b) (hΔ : Δ+a+a' ≤ b*a₄^2) :
    perSeed I H η R y ν Δ a₄ r₄ *
        (price I a (Heat.bias a₄) * price I a' (Heat.bias a₄)) *
        σ₄^2 ≤ limitDensity I*F₆ := by
  let _ := h.cold.ne
  apply pay_at_width h.unit h.factor ht hΔ
  rw [mul_pow,sq v]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right h.pos.le (hv.trans (min_le_left ..))).trans hv) (sq_nonneg _)

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X} [NeZero L]
    (g : Grid δ L) {U μ β θ : ℝ}

theorem Coupled.funds (i : I) (hw : 4*w₄ ≤ L)
    (ht : θ ∈ Set.Icc (0:ℝ) (1/4)) (hU : 0 ≤ U) (hβ : 0 ≤ β)
    (hl : Supply.Estimate g w₄ ρ₄ t U μ β) :
    let _ := h.cold.ne
    ∀ᶠ n in atTop, fundedLists g t U μ β i w₄ (Heat.bias a₄) r₄ θ b₄ n := by
  let _ := h.cold.ne
  have hn := h.density I
  exact funds_at_width g i h.unit h.factor
    ((le_mul_of_one_le_left hn.1.le (by norm_num : (1:ℝ) ≤ 10^12)).trans hn.2)
    (h.capped I).2 (h.capped I).1 hw ht hU hβ hl

theorem Coupled.electronic :
    let _ := h.cold.ne
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      10^24 ≤ ν*(β*AH.scale t U) → ∀ l : ℕ, 4*w₄ ≤ side l →
      ∀ θ ∈ Set.Icc (0:ℝ) (1/4), ∀ᶠ n in atTop,
      (∀ i, fundedLists (plane l) t U (chem 2 t U ν) β i w₄ (Heat.bias a₄)
         (seedRate Bool m w₄ c₄) θ (occupancyCap Bool K ν) n) ∧
      (∀ i, fundedLists (Spectral.cube l) t U (chem 3 t U ν) β i w₄ (Heat.bias a₄)
         (seedRate (Fin 3) m w₄ c₄) θ (occupancyCap (Fin 3) K ν) n) := by
  let _ := h.cold.ne
  obtain ⟨ε,hε,he⟩ := Supply.physical h.cold
  refine ⟨ε,hε,?_⟩
  intro t U β ht hU hsmall hb l hl θ hθ
  have hβ : 0 ≤ β := by
    have hv := h.cold.pos
    have hj : 0 < AH.scale t U := by unfold AH.scale; positivity
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 10^24).trans hb) hv) hj
  obtain ⟨h₂,h₃⟩ := he t U β ht hU hsmall hb l hl
  have h₂' : Supply.Estimate (plane l) w₄ (baseDensity Bool K ν) t U (chem 2 t U ν) β :=
    by simpa [baseDensity] using h₂
  have h₃' : Supply.Estimate (Spectral.cube l) w₄ (baseDensity (Fin 3) K ν) t U (chem 3 t U ν) β :=
    by simpa [baseDensity] using h₃
  exact (Filter.eventually_all.mpr fun i => h.funds (plane l) i hl hθ hU.le hβ h₂').and
    (Filter.eventually_all.mpr fun i => h.funds (Spectral.cube l) i hl hθ hU.le hβ h₃')

end AH.Census.Group.Heat.Motion
