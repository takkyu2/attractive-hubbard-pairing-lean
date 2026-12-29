module

public import Pairing.FuelFactor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Choosing the ratio of bridge time to smoothing time independently of the mesh -/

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
local notation "Z₆" => (w:ℝ)
local notation "F₆" => fill I m
local notation "r₆" => seedRate I m w c
local notation "Q₆" => seedToll I H η R y ν Δ
local notation "G₆" => price I a (Heat.bias Z₆)
local notation "G₇" => price I a' (Heat.bias Z₆)
local notation "P₆" => perSeed I H η R y ν Δ Z₆ r₆

def timeShare (I : Type) [Fintype I] (b c : ℝ) :=
  min 1 (limitDensity I / scanFactor I b c)

theorem timeShare_pos (I : Type) [Fintype I] (b : ℝ) (hc : 0 < c) :
    0 < timeShare I b c :=
  lt_min zero_lt_one (div_pos (limitDensity_pos I) (scanFactor_pos I b hc))

theorem pay_at_width (hm : 1 ≤ x₀) (hc : 0 < c)
    (ht : Q₆ ≤ b) (hΔ : Δ+a+a' ≤ b*Z₆^2)
    (hs : σ^2 ≤ timeShare I b c * Z₆^2) :
    P₆*(G₆*G₇)*σ^2 ≤ limitDensity I*F₆ := by
  have hw := width_pos w
  have hf := zero_lt_one.trans_le (fill_one (I := I) hm)
  have hb := scanFactor_pos I b hc
  have he := hs.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  apply (mul_le_mul (seed_cost hm hc ht hΔ) he (sq_nonneg _) (by positivity)).trans_eq
  field_simp

theorem price_threshold (hc : 0 < c) (b : ℝ) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (v : ℝ), 0 ≤ v → v ≤ q →
    ∀ (w : ℕ) [NeZero w] (m : ℕ) (H η R y ν Δ a a' : ℝ),
        1 ≤ (m:ℝ) → seedToll I H η R y ν Δ ≤ b → Δ+a+a' ≤ b*(w:ℝ)^2 →
        perSeed I H η R y ν Δ w (seedRate I m w c) *
        (price I a (Heat.bias w)*price I a' (Heat.bias w)) * (v*w)^2 ≤
        limitDensity I * fill I m := by
  have hq := timeShare_pos I b hc
  refine ⟨timeShare I b c,hq,min_le_left ..,?_⟩
  intro v hv hv' j _ l H' η' R' y₀ ν' Δ' a₀ a₁ hl ht hΔ
  apply pay_at_width hl hc ht hΔ
  rw [mul_pow,sq v]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hv (hv'.trans (min_le_left ..))).trans hv') (sq_nonneg _)

end AH.Census.Group.Heat.Motion
